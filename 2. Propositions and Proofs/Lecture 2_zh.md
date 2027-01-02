# 2. 命题与逻辑

```lean
import Mathlib.Tactic
```


## 2.1 公理、`sorry` 与一致性

`axiom` 不附证明地向系统加入一个新常量。一旦被接受，它就可以在后续证明中自由使用。
如果这些公理合起来不一致，就能证明 `False`，而由 `False` 可以推出一切。
后面我们会看到这条规则。

`sorry` 则不同，它不是公理。
它是一个临时占位符，告诉 Lean「这个证明尚未完成」。
它在开发过程中很有用，但 `sorry` 不保证正确性。
一份完成的形式化证明不应包含任何 `sorry`。

Lean 内建的公理包括函数外延性、命题外延性，
以及使类型论按预期运转所需的其他公理。
我们应当清楚自己加入了哪些假设。

```lean
-- 一个假设性的不安全演示：不要随意使用。
axiom Magic : 1 + 1 = 3 -- 我们通过假设存在 `1 + 1 = 3` 的证明 `Magic` 来声称 `1 + 1 = 3` 为真。

theorem magic_consequence : 1 + 1 = 3 := by
  exact Magic

-- 对比：`sorry` 标记一个未完成的证明。
theorem incomplete : 1 + 1 = 3 := sorry
```

## 2.2 命题与 Tactic 证明

在第 1 讲中，我们学习了命题及其证明，它们建立在 Curry–Howard 对应之上。

回顾：
- 命题 `P : Prop` 是一个类型。
- `P` 的证明是类型 `P` 的一个项。
- 证明 `P` 为真，就是构造类型 `P` 的某个居民。

Lean 的基础逻辑是构造性的，经典逻辑是*可选*扩展。

### 2.2.1 `True` 与 `False`

回顾：
`Bool` 是用于计算的归纳类型（活在 `Type` 里），有两个构造子：`true`、`false`。
我们可以对 `Bool` 类型的项使用 `#eval`。

现在认识 `True` 和 `False`，它们活在 `Prop` 里。
不要混淆：
- `true : Bool`        用于计算的布尔值
- `True : Prop`        永真命题，有一个构造子 `True.intro`
- `false : Bool`       用于计算的布尔值
- `False : Prop`       矛盾命题，没有构造子

```lean
#check True
#check False
#check trivial -- 与 True.intro 相同

theorem example1 : True := by trivial
theorem example1' : True := True.intro
```

「 ex falso quodlibet」（由假推出一切）推理有三种变体。
它们基于同一个逻辑原则，但为不同场合设计：
1. `False.rec` 是归纳类型 `False` 自动生成的最原始的内建递归子（后面讲归纳类型时涉及）。
   它遵循归纳类型的一般消去模式。
2. `False.elim` 是建立在 `False.rec` 之上的便利包装。
   它直接表达「从 `False` 推出任意结论」，更贴合我们的逻辑直觉。
3. `absurd` 是一个组合好的助手：它接受一个陈述及其否定，在内部产生 `False`，
   再应用爆炸原理得到最终目标。它省去了手写 `h2 h1` 这一步。

```lean
#check False.elim
#check False.rec
#check absurd

theorem example2 (P : Prop) (h : False) : P := by contradiction
theorem example2' (P : Prop) (h : False) : P := False.elim h
example (P : Prop) (h : False) : P := False.rec (fun _ => P) h
example (P : Prop) (h1 : P) (h2 : ¬ P) (Q : Prop) : Q := absurd h1 h2
```

### 2.2.2 蕴含

蕴含 `P → Q` 恰好就是函数类型。
`P → Q` 的证明是一个函数：接受任意的 `P` 的证明并返回 `Q` 的证明。

- `intro`：构造蕴含，假设前件。
- `apply`：使用蕴含，按假言推理正向推进。

```lean
variable (P Q R : Prop)
#check P → Q

example (q : Q)  : P → Q := by
  intro x
  exact q

example (p : P) (h : P → Q) : Q := by
  apply h
  exact p

example (P Q R : Prop) (p : P) (h : Q → R) (j : P → Q) : R := by
  apply h
  apply j
  exact p

theorem imp_example : P → Q → P := by
  intro hp hq
  exact hp

theorem imp_trans : (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  apply hqr
  apply hpq
  exact hp

-- 最后几步也可以缩写：
theorem imp_trans' : (P → Q) → (Q → R) → (P → R) := by
  intro hpq hqr hp
  exact hqr (hpq hp)
```

### 2.2.3 合取与析取

`P ∧ Q` 表示 `P` 和 `Q` 都成立，当且仅当 `P` 与 `Q` 都为真。

```lean
#check P ∧ Q
variable (s : P ∧ Q)
#check s.left
#check s.right
#check s.1
#check s.2

variable (t : P ∧ Q ∧ R) -- `P ∧ Q ∧ R` 表示 `P ∧ (Q ∧ R)`，而不是 `(P ∧ Q) ∧ R`。
#check t.1
#check t.2
#check t.2.1
#check t.2.2

-- 如果合取在条件里，可以用 tactic `rcases` 拆解它。
-- 如果合取在目标里，可以用 tactic `constructor` 拆解它。
theorem and_comm' : P ∧ Q → Q ∧ P := by
  intro h
  rcases h with ⟨hp, hq⟩
  constructor
  exact hq
  exact hp

-- 也可以用 `·` 或 `{}` 清晰标出每个分支。
theorem and_comm'' : P ∧ Q → Q ∧ P := by
  intro h
  rcases h with ⟨hp, hq⟩
  constructor
  · exact hq
  · exact hp

theorem and_comm''' : P ∧ Q → Q ∧ P := by
  intro h
  rcases h with ⟨hp, hq⟩
  constructor
  {exact hq}
  {exact hp}

-- 最后几步也可以缩写：
theorem and_comm'''': P ∧ Q → Q ∧ P := by
  intro h
  exact ⟨h.2, h.1⟩
```

`P ∨ Q` 表示 `P` 或 `Q` 至少一个成立，当且仅当 `P` 为真或 `Q` 为真。

```lean
#check P ∨ Q
variable (hp : P) (hq : Q)
#check Or.inr hq
#check Or.inl hp
```

如果析取在条件里，可以用 tactic `rcases`、`cases` 或 `cases'` 拆解它。

```lean
example (h : P ∨ Q) : R := by
  rcases h with hp | hq
  /- 这里 h 是一个析取。
  与我们前面用 `rcases` 处理合取对比，这里把 `⟨h1,h2⟩` 换成了 `h1 | h2`。-/
  · sorry
  · sorry

example (h : P ∨ Q) : R := by
  cases h with
  | inl hp => sorry
  | inr hq => sorry

example (h : P ∨ Q) : R := by
  cases' h with hp hq
  · sorry
  · sorry

-- 如果析取在目标里，可以用 tactic `left` 和 `right` 拆解它。
theorem or_comm' : P ∨ Q → Q ∨ P := by
  intro h
  rcases h with hp | hq
  right
  exact hp
  left
  exact hq
```

### 2.2.4 否定

否定定义为 `¬ P := P → False`。

```lean
#check ¬P
example : (¬P) = (P → False) := rfl

example (h : P → False) : ¬P := by
  intro p
  apply h
  exact p

example (p : P) (h : ¬P) : False := by
  contradiction

theorem neg_contra : (P → Q) → (¬ Q → ¬ P) := by
  intro hpq hnq hp
  unfold Not at hnq
  apply hnq
  apply hpq
  exact hp
```

### 2.2.5 双条件

`P ↔ Q` 定义为 `(P → Q) ∧ (Q → P)`。

```lean
variable (h : P ↔ Q)
#check h.mp
#check h.mpr
#check h.1
#check h.2

theorem iff_and_comm : (P ∧ Q) ↔ (Q ∧ P) := by
  constructor
  · exact and_comm' P Q
  · exact and_comm' Q P
```

## 2.3 量词

### 2.3.1 全称量词

`∀ x : α, P x` 是一个依赖函数类型（Π 类型），定义为 `(x : α) → P x`。
一个证明接受任意的 `x : α` 并给出 `P x` 的证明。

```lean
variable (α : Type) (P Q : α → Prop)

example : (∀ x : α, P x) = ((x : α) → P x) := rfl

theorem forall_and' : (∀ x : α, P x) ∧ (∀ x : α, Q x) → (∀ x : α, P x ∧ Q x) := by
  intro h x
  exact ⟨h.1 x, h.2 x⟩
```

### 2.3.2 存在量词

`∃ x : α, P x` 是归纳谓词 `Exists`。
要构造它，需提供一个见证和一份证明。
但它是一个命题：我们不能直接把见证提取出来。

```lean
namespace Hidden
inductive Exists {α : Sort u} (p : α → Prop) : Prop where
  | intro (w : α) (h : p w) : Exists p
end Hidden

example : (∃ x : α, P x) = (Exists (fun x : α => P x)) := rfl

example : ∃ x : ℕ, x > 0 := by
  exact ⟨1, Nat.zero_lt_succ 0⟩

-- 等价地，可以用 `use` 提供见证、用 `trivial` 提供证明。
example : ∃ x : ℕ, x > 0 := by
  use 1
  trivial

theorem exists_and : (∃ x : α, P x ∧ Q x) → (∃ x : α, P x) := by
  intro h
  rcases h with ⟨x, hxP, hxQ⟩
  exact ⟨x, hxP⟩
```

## 2.4 等式

等式 `=` 是一个归纳类型。
它唯一的构造子是 `rfl`，证明 `a = a`。
有两个重要概念：
- 定义相等：由 Lean 自动归约，对用户不可见。
- 命题相等：我们必须证明的一个陈述。

处理等式的 tactic：
- `rw [h]` 用等式 `h` 改写。
- `rw [← h]` 沿反方向改写。

```lean
variable (a b c : ℕ)

theorem eq_trans (h1 : a = b) (h2 : b = c) : a = c := by
  rw [← h2]
  rw [← h1]
theorem eq_trans' (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1]
  rw [h2]

-- 简单些，可以写 `rw [h1, h2]` 把改写串起来。
theorem eq_trans'' (h1 : a = b) (h2 : b = c) : a = c := by
  rw [← h2, ← h1]
theorem eq_trans''' (h1 : a = b) (h2 : b = c) : a = c := by
  rw [h1, h2]
```

## 2.5 直觉主义逻辑与经典逻辑

Lean 的核心类型论遵循直觉主义逻辑。
在直觉主义逻辑里，证明是构造性的：
要证明 `P ∨ Q`，必须给出 `P` 的证明或 `Q` 的证明；
要证明 `∃ x, P x`，必须给出一个明确的见证 `x` 以及 `P x` 的证明。

直觉主义逻辑不接受排中律（LEM）作为普遍原则：
对任意命题 `P`，`P ∨ ¬ P` 并非自动为真。

经典逻辑加上了 LEM。有了 LEM，我们获得非构造性推理。
一个典型的、在纯直觉主义逻辑里证不出、但在经典逻辑里可证的例子是双重否定消去：
`¬ ¬ P → P`。

其他等价的经典原理：
- 反证法：要证明 `P`，就从 `¬ P` 推出 `False`。
- `¬ (¬ P ∧ ¬ Q) → P ∨ Q`（析取的德摩根律，构造性地不成立）。

所有直觉主义定理在经典逻辑里依然成立。
经典逻辑严格更强：它能证明没有构造性证明的陈述。

```lean
variable (P : Prop)
example : P ∨ ¬ P := Classical.em P

example : ¬ ¬ P → P := by
  intro hnnP
  have hlem : P ∨ ¬ P := Classical.em P
  cases hlem with
  | inl hp => exact hp
  | inr hnp => contradiction

-- 简单些，可以用 tactic `by_contradiction` 来证明 `¬ ¬ P → P`。
#check by_contradiction

example : ¬ ¬ P → P := by
  intro hnnp
  apply by_contradiction
  exact hnnp
```
