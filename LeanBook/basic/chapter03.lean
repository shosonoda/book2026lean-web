/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 3 章　タクティクを用いた証明
-- 本書に掲載したコードです．
-- `sorry` は演習問題で読者が埋める箇所です．
-- 解答例は LeanBook/answers/ にあります．

-- ## 3.1　タクティクモードの読み方

-- ### ゴールを見ながら書く

import Mathlib
set_option linter.missingDocs false

namespace Chapter03

theorem and_swap (P Q : Prop) : P ∧ Q → Q ∧ P := by
  intro h
  constructor
  · exact h.right
  · exact h.left

-- ### タクティクは証明項を作る

/-- info: theorem Chapter03.and_swap : ∀ (P Q : Prop), P ∧ Q → Q ∧ P :=
fun P Q h ↦ ⟨h.right, h.left⟩ -/
#guard_msgs in
#print and_swap

-- ## 3.2　計算する

-- ### 数値の計算：`norm_num`

example : (2 : ℝ) + 2 = 4 := by
  norm_num

example : (3 : ℝ) / 2 < 2 := by
  norm_num

-- ### 等式による書き換え：`rw`

/-- info: mul_comm.{u_1} {G : Type u_1} [CommMagma G] (a b : G) : a * b = b * a -/
#guard_msgs in
#check mul_comm
/-- info: mul_assoc.{u_1} {G : Type u_1} [Semigroup G] (a b c : G) : a * b * c = a * (b * c) -/
#guard_msgs in
#check mul_assoc

example (a b c : ℝ) : a * b * c = b * (a * c) := by
  rw [mul_comm a b]
  rw [mul_assoc b a c]

example (a b c d : ℝ) (h₁ : c = d * a + b) (h₂ : b = a * d) : c = 2 * a * d := by
  rw [h₂] at h₁
  rw [h₁]
  ring

-- ### 環の等式：`ring`

example (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  ring

example (a b : ℝ) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  ring

-- ### 計算の連鎖：`calc`

example (a b : ℝ) : (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2 := by
  calc (a + b) ^ 2
      = (a + b) * (a + b) := by rw [pow_two]
    _ = a * a + 2 * (a * b) + b * b := by ring
    _ = a ^ 2 + 2 * a * b + b ^ 2 := by ring

example (a b c : ℝ) (h₁ : a ≤ b) (h₂ : b < c) : a < c + 1 := by
  calc a ≤ b := h₁
    _ < c := h₂
    _ < c + 1 := by linarith

-- ## 3.3　定理を使う

-- ### 定理の主張を確かめる

/-- info: le_trans.{u_1} {α : Type u_1} [Preorder α] {a b c : α} : a ≤ b → b ≤ c → a ≤ c -/
#guard_msgs in
#check le_trans

-- ### 証明項を直接与える：`exact`

example (a b c : ℝ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  exact le_trans h₁ h₂

-- ### 後ろ向きに進む：`apply`

example (a b c : ℝ) (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  apply le_trans h₁
  exact h₂

-- ### 前向きに進む：`have`

example (a b c d : ℝ) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d) : a ≤ d := by
  have h₄ : a ≤ c := le_trans h₁ h₂
  exact le_trans h₄ h₃

-- ### 一次不等式：`linarith`

example (a b : ℝ) (h : a ≤ b) : a + 1 ≤ b + 2 := by
  linarith

example (x y : ℝ) (h₁ : x + y ≤ 3) (h₂ : x - y ≤ 1) : x ≤ 2 := by
  linarith

example (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  have h : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  linarith

-- ## 3.4　論理結合子を扱う

-- ### 含意と全称：`intro`・`apply`・`specialize`

example (f g : ℝ → ℝ) (hf : Monotone f) (hg : Monotone g) :
    Monotone (fun x => f x + g x) := by
  intro a b hab
  apply add_le_add
  · exact hf hab
  · exact hg hab

-- ### 存在：`use`・`obtain`

example : ∃ x : ℝ, 2 < x ∧ x < 3 := by
  use 5 / 2
  constructor
  · norm_num
  · norm_num

/-- 関数 `f` のすべての値が `a` 以下である． -/
def FnUb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, f x ≤ a

example (f g : ℝ → ℝ) (hf : ∃ a, FnUb f a) (hg : ∃ b, FnUb g b) :
    ∃ c, FnUb (fun x => f x + g x) c := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  use a + b
  intro x
  exact add_le_add (ha x) (hb x)

-- ### 連言と同値：`constructor`・`obtain`・`rw`

example (a b : ℝ) (hab : 0 ≤ a ∧ 0 ≤ b) : 0 ≤ a * b := by
  obtain ⟨ha, hb⟩ := hab
  exact mul_nonneg ha hb

example (x : ℝ) (h : |x| < 1) : -1 < x ∧ x < 1 := by
  rw [abs_lt] at h
  exact h

example (x : ℝ) (h : |x| < 1) : x < 1 :=
  (abs_lt.mp h).2

-- ### 選言：`left`・`right`・`rcases`

example (x : ℝ) : x ≤ |x| := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h]
    linarith

-- ### 分解のパターン

example (P Q R : Prop) : P ∧ Q → Q ∨ R := by
  intro h
  obtain ⟨_, hQ⟩ := h
  left
  exact hQ

example (P Q R : Prop) : P ∧ Q → Q ∨ R := by
  rintro ⟨_, hQ⟩
  left
  exact hQ

-- ### 否定：`intro`・`by_contra`・`push Not`

example (f : ℝ → ℝ) (h : ∀ a, ∃ x, f x > a) : ¬ ∃ a, FnUb f a := by
  intro hub
  obtain ⟨a, ha⟩ := hub
  obtain ⟨x, hx⟩ := h a
  have hxa : f x ≤ a := ha x
  linarith

example (a b : ℝ) (h : ∀ ε > 0, a ≤ b + ε) : a ≤ b := by
  by_contra hab
  have hlt : b < a := lt_of_not_ge hab
  have h' : a ≤ b + (a - b) / 2 := h ((a - b) / 2) (by linarith)
  linarith

example (f : ℝ → ℝ) (h : ¬ ∃ a, ∀ x, f x ≤ a) : ∀ a, ∃ x, f x > a := by
  push Not at h
  exact h

-- ## 3.5　証明を構造化する

-- ### 十分条件に置き換える：`suffices`

example (a b c : ℝ) (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  suffices h' : 0 ≤ (b - a) * c by linarith
  apply mul_nonneg
  · linarith
  · exact hc

-- ### ゴールを明示する：`show`

example (f : ℝ → ℝ) (a : ℝ) (h : FnUb f a) : f 0 ≤ a := by
  show f 0 ≤ a
  exact h 0

-- ### 同じタクティクをすべてのゴールに使う：`<;>`

example : ∃ x : ℝ, 2 < x ∧ x < 3 := by
  use 5 / 2
  constructor <;> norm_num

-- ## 3.6　帰納法

-- ### 自然数についての帰納法

example (n : ℕ) : 2 * ∑ i ∈ Finset.range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

-- ### 帰納的に定義された述語

/-- 偶数の帰納的な定義．`0` は偶数であり，`n` が偶数ならば `n + 2` も偶数である． -/
inductive IsEven' : ℕ → Prop
  | zero : IsEven' 0
  | add_two (n : ℕ) : IsEven' n → IsEven' (n + 2)

example : IsEven' 4 := by
  apply IsEven'.add_two
  apply IsEven'.add_two
  exact IsEven'.zero

theorem exists_of_isEven' {n : ℕ} (h : IsEven' n) : ∃ k, n = 2 * k := by
  induction h with
  | zero => exact ⟨0, rfl⟩
  | add_two n _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by omega⟩

-- ## 3.7　等式を示す道具

example : (fun x : ℝ => (x + 1) ^ 2) = (fun x => x ^ 2 + 2 * x + 1) := by
  funext x
  ring

-- ## 3.8　単純化と自動化

-- ### 単純化：`simp`

example (x : ℝ) : x + 0 = x := by
  simp

example (x : ℝ) (f : ℝ → ℝ) (h : f 0 = 1) : f (x * 0) + 0 = 1 := by
  simp [h]

-- ### その他の自動化タクティク

example (x : ℝ) (hx : 0 < x) : 0 < x ^ 2 + x := by
  positivity

example (m n : ℕ) (h : m < n) : m + 1 ≤ n := by
  omega

example (P Q R : Prop) (hPQ : P → Q) (hQR : Q → R) : P → R := by
  aesop

-- ## 3.9　例題：数列の収束

-- ### 定義

/-- 数列 `s` が `a` に収束する． -/
def ConvergesTo (s : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε

-- ### 定数列の収束

theorem convergesTo_const (a : ℝ) : ConvergesTo (fun _ => a) a := by
  intro ε hε
  use 0
  intro n _
  rw [sub_self, abs_zero]
  exact hε

-- ### 和の収束

theorem convergesTo_add {s t : ℕ → ℝ} {a b : ℝ}
    (hs : ConvergesTo s a) (ht : ConvergesTo t b) :
    ConvergesTo (fun n => s n + t n) (a + b) := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨N₁, h₁⟩ := hs (ε / 2) hε2
  obtain ⟨N₂, h₂⟩ := ht (ε / 2) hε2
  use max N₁ N₂
  intro n hn
  have hn₁ : n ≥ N₁ := le_of_max_le_left hn
  have hn₂ : n ≥ N₂ := le_of_max_le_right hn
  calc |s n + t n - (a + b)|
      = |(s n - a) + (t n - b)| := by ring_nf
    _ ≤ |s n - a| + |t n - b| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (h₁ n hn₁) (h₂ n hn₂)
    _ = ε := by ring

-- ## 演習問題

example (a b c : ℝ) (h : a = b + c) : a - c = b := by
  sorry

example (a b c d : ℝ) (h₁ : a ≤ b) (h₂ : b = c) (h₃ : c < d) : a < d := by
  sorry

example (a b : ℝ) : a * b ≤ (a ^ 2 + b ^ 2) / 2 := by
  sorry

/-- 関数 `f` のすべての値が `a` 以上である． -/
def FnLb (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ x, a ≤ f x

example (f g : ℝ → ℝ) (hf : ∃ a, FnLb f a) (hg : ∃ b, FnLb g b) :
    ∃ c, FnLb (fun x => f x + g x) c := by
  sorry

example (x : ℝ) : -x ≤ |x| := by
  sorry

example (n : ℕ) : ∑ i ∈ Finset.range (n + 1), (2 * i + 1) = (n + 1) ^ 2 := by
  sorry

theorem convergesTo_const_mul {s : ℕ → ℝ} {a : ℝ} (c : ℝ) (hs : ConvergesTo s a) :
    ConvergesTo (fun n => c * s n) (c * a) := by
  sorry

end Chapter03
