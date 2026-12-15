// Run node check_switches.js from the directory containing this file.
// Exhaustive checks on small graphs. Bit i is switch i in the vertex list.
// Truth table bit j records permission to toggle for local input j. Inputs
// follow the neighbor list, with the first neighbor as the low-order bit.
"use strict";

const assert = require("node:assert/strict");
const array = (n, f) => Array.from({length: n}, (_, i) => f(i));
const bit = (x, i) => (x >> i) & 1;

// Each input's influence is increasing (+1), decreasing (-1), irrelevant
// (0), or mixed (null). Arbitrary constants and ignored neighbors are allowed.
function influences(table, k) {
  return array(k, i => {
    let sign = 0;
    for (let j = 0; j < 1 << k; ++j) {
      if (bit(j, i)) continue;
      const d = bit(table, j | (1 << i)) - bit(table, j);
      if (d && d === -sign) return null;
      if (d) sign = d;
    }
    return sign;
  });
}

// The closure test asks whether an enabling neighborhood is possible if
// previously released sites can be set independently. Cache this question
// for every original state x and candidate set m, before exploring any paths.
function makeGate(n, neighbors, table) {
  const sign = influences(table, neighbors.length);
  const size = 1 << n;
  const enabled = array(size, x => {
    let j = 0;
    neighbors.forEach((w, pos) => { j |= bit(x, w) << pos; });
    return bit(table, j);
  });
  const possible = new Uint8Array(size * size);
  for (let x = 0; x < size; ++x) {
    for (let m = 0; m < size; ++m) {
      for (let y = 0; y < size; ++y) {
        if (enabled[y] && ((x ^ y) & ~m) === 0) {
          possible[x * size + m] = 1;
          break;
        }
      }
    }
  }
  return {table, sign, enabled, possible};
}

function closure(gates, x) {
  const offset = x << gates.length;
  let mobile = 0, prev;
  do {
    prev = mobile;
    for (let v = 0; v < gates.length; ++v) {
      if (gates[v].possible[offset + mobile]) mobile |= 1 << v;
    }
  } while (prev !== mobile);
  return mobile;
}

// Ground truth by BFS on the actual legal flips. A coordinate is mobile if
// some state in the component disagrees with its value at the BFS root.
function components(gates) {
  const size = 1 << gates.length;
  const group = Array(size).fill(-1);
  const mobile = [];
  for (let root = 0; root < size; ++root) {
    if (group[root] !== -1) continue;
    const queue = [root];
    const id = mobile.length;
    group[root] = id;
    let mask = 0;
    for (let head = 0; head < queue.length; ++head) {
      const x = queue[head];
      mask |= root ^ x;
      for (let v = 0; v < gates.length; ++v) {
        if (!gates[v].enabled[x]) continue;
        const y = x ^ (1 << v);
        if (group[y] === -1) {
          group[y] = id;
          queue.push(y);
        }
      }
    }
    mobile.push(mask);
  }
  return {group, mobile};
}

// For each removed source w, record the uses of w grouped by connected
// component of G-w. All nonzero signs within a group must agree.
function usesByComponent(graph) {
  const uses = [];
  for (let w = 0; w < graph.length; ++w) {
    const seen = new Set([w]);
    for (const root of graph[w]) {
      if (seen.has(root)) continue;
      const part = [];
      const queue = [root];
      seen.add(root);
      for (const v of queue) {
        const pos = graph[v].indexOf(w);
        if (pos >= 0) part.push([v, pos]);
        for (const u of graph[v]) {
          if (!seen.has(u)) {
            seen.add(u);
            queue.push(u);
          }
        }
      }
      if (part.length > 1) uses.push(part);
    }
  }
  return uses;
}

function compatible(gates, uses) {
  for (const part of uses) {
    let sign = 0;
    for (const [v, pos] of part) {
      const d = gates[v].sign[pos];
      if (d === null || (d && d === -sign)) return false;
      if (d) sign = d;
    }
  }
  return true;
}

function check(graph) {
  const n = graph.length;
  const choices = graph.map(neighbors => {
    const k = neighbors.length;
    // Only n <= 5 and degrees <= 4 occur in the finite audit.
    assert.ok(k <= 4);
    const result = [];
    for (let table = 0; table < 2 ** (2 ** k); ++table) {
      if (!influences(table, k).includes(null)) result.push(makeGate(n, neighbors, table));
    }
    return result;
  });
  const uses = usesByComponent(graph);
  const gates = [];
  let assignments = 0, groups = 0;
  function enumerate(i) {
    if (i < n) {
      for (const gate of choices[i]) {
        gates[i] = gate;
        enumerate(i + 1);
      }
      return;
    }
    if (!compatible(gates, uses)) return;
    ++assignments;
    const {group, mobile} = components(gates);
    groups += mobile.length;
    const bySignature = new Map();
    const byComponent = [];
    for (let x = 0; x < group.length; ++x) {
      const m = closure(gates, x);
      const signature = (m << n) | (x & ~m);
      const id = group[x];
      if (mobile[id] !== m ||
          (bySignature.has(signature) && bySignature.get(signature) !== id) ||
          (byComponent[id] !== undefined && byComponent[id] !== signature)) {
        throw new Error(JSON.stringify({graph, tables: gates.map(g => g.table), x, m, group, mobile}));
      }
      bySignature.set(signature, id);
      byComponent[id] = signature;
    }
  }
  enumerate(0);
  return {assignments, states: assignments * (1 << n), groups};
}

// One labeling per unlabelled tree shape through five vertices. Every
// disconnected forest factors into independent checks of its trees.
function tree(parents) {
  const graph = array(parents.length + 1, () => []);
  parents.forEach((parent, i) => {
    graph[i + 1].push(parent);
    graph[parent].push(i + 1);
  });
  return graph;
}

const shapes = [[], [0], [0, 1], [0, 1, 2], [0, 0, 0],
                [0, 1, 2, 3], [0, 0, 0, 0], [0, 0, 0, 1]];
const total = {assignments: 0, states: 0, groups: 0};
for (const parents of shapes) {
  const result = check(tree(parents));
  for (const key of Object.keys(total)) total[key] += result[key];
}
assert.deepEqual(total, {assignments: 702642, states: 22321988, groups: 3517282});
console.log("Eight tree shapes", total);

const triangle = [[2,1], [0,2], [1,0]];
const square = [[3,1], [0,2], [1,3], [2,0]];
const pendant = [[2,1,3], [0,2], [1,0], [0]];
for (const [name, graph, assignments, groups] of [
  ["triangle", triangle, 1180, 3271],
  ["square", square, 12544, 49393],
  ["triangle with leaf", pendant, 30176, 113163]
]) {
  const result = check(graph);
  assert.deepEqual(result, {assignments, states: assignments * (1 << graph.length), groups});
  console.log(name, result);
}

// Negative controls. Print states in a,b,c,... order with the low bit first.
function witness(graph, tables, expected, allMobile) {
  const gates = graph.map((neighbors, i) => makeGate(graph.length, neighbors, tables[i]));
  const unate = gates.every(g => !g.sign.includes(null));
  assert.ok(!unate || !compatible(gates, usesByComponent(graph)));
  const {group, mobile} = components(gates);
  const parts = mobile.map(() => []);
  const full = group.length - 1;
  for (let x = 0; x < group.length; ++x) {
    const letters = graph.map((_, i) => bit(x, i)).join("");
    parts[group[x]].push(letters);
    if (allMobile) {
      assert.equal(closure(gates, x), full);
      assert.equal(mobile[group[x]], full);
    }
  }
  const canonical = sets => sets.map(set => set.sort().join(" ")).sort();
  assert.deepEqual(canonical(parts), expected.sort());
  if (!allMobile) {
    assert.equal(closure(gates, 0), full);
    assert.equal(closure(gates, 2), full);
    assert.notEqual(group[0], group[2]);
    assert.notEqual(mobile[group[0]], full);
  }
}

// On the path the end gates prefer b=0 and b=1. The middle requires a=c.
witness(tree([0,1]), [1,9,2], ["000 010 011 100", "001 101 110 111"], true);
// A triangle can make closure overestimate mobility.
witness(triangle, [1,4,14], ["000 100 101", "001 010 011", "110 111"], false);
// On a square every switch really moves in each of two disjoint groups.
witness(square, [1,7,8,14], ["0000 0100 1000 1001 1100 1101 1110 1111",
                             "0001 0010 0011 0101 0110 0111 1010 1011"], true);
console.log("Three counterexamples confirmed.");
