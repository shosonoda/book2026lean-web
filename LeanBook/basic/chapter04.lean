/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 4 章　Mathlib の使い方
-- 本書に掲載したコードです．
-- `sorry` は演習問題で読者が埋める箇所です．
-- 解答例は LeanBook/answers/ にあります．

-- ## 4.1　Mathlib とは

-- ### 読み込み方

import Mathlib
set_option linter.missingDocs false

namespace Chapter04

open Filter Topology
open scoped NNReal ENNReal

-- ## 4.2　定理の主張を解剖する

-- ### 例：連続関数の和は連続である

/-- info: Continuous.add.{u_1, u_2} {M : Type u_1} [TopologicalSpace M] [Add M] [ContinuousAdd M] {X : Type u_2}
  [TopologicalSpace X] {f g : X → M} (hf : Continuous f) (hg : Continuous g) : Continuous (f + g) -/
#guard_msgs in
#check Continuous.add

-- ### 定理を使う

example (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x + g x) :=
  Continuous.add hf hg

example (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x + g x) :=
  hf.add hg

-- ## 4.3　型クラスの階層

-- ### 代数的構造を型クラスで表す

example {G : Type*} [Group G] (a b : G) : (a * b)⁻¹ = b⁻¹ * a⁻¹ :=
  mul_inv_rev a b

example {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (c : K) (v w : V) :
    c • (v + w) = c • v + c • w :=
  smul_add c v w

-- ### 具体的な型のインスタンス

/-- info: Real.instField -/
#guard_msgs in
#synth Field ℝ
/-- info: PseudoMetricSpace.toUniformSpace.toTopologicalSpace -/
#guard_msgs in
#synth TopologicalSpace ℝ

-- ### 一般的な定理を具体的な型に使う

/-- info: add_comm.{u_1} {G : Type u_1} [AddCommMagma G] (a b : G) : a + b = b + a -/
#guard_msgs in
#check add_comm

example (a b : ℝ) : a + b = b + a :=
  add_comm a b

example (a b : ℤ) : a + b = b + a :=
  add_comm a b

-- ## 4.4　束ねられた写像と部分対象

-- ### 準同型

example {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : G) :
    f (a * b) = f a * f b :=
  map_mul f a b

example {G H : Type*} [Group G] [Group H] (f : G →* H) : f 1 = 1 :=
  map_one f

example {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (c : K) (v : V) :
    f (c • v) = c • f v :=
  map_smul f c v

-- ### 部分対象

example {G : Type*} [Group G] (H : Subgroup G) (a b : G) (ha : a ∈ H) (hb : b ∈ H) :
    a * b ∈ H :=
  H.mul_mem ha hb

-- ## 4.5　型の変換

-- ### 数の型の間の埋め込み

example (n : ℕ) : (n : ℝ) ≥ 0 :=
  Nat.cast_nonneg n

example (n : ℕ) : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
  push_cast
  rfl

example (n : ℕ) : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
  norm_cast

example (m n : ℕ) (h : (m : ℝ) ≤ n) : m ≤ n := by
  exact_mod_cast h

-- ### 部分型

example (x : {x : ℝ // 0 < x}) : 0 < (x : ℝ) :=
  x.property

-- ## 4.6　集合と関数

-- ### 集合

example (s t : Set ℝ) (h : s ⊆ t) (x : ℝ) (hx : x ∈ s) : x ∈ t :=
  h hx

example : (3 : ℝ) ∈ {x : ℝ | 0 < x} := by
  change (0 : ℝ) < 3
  norm_num

-- ### 集合の等式

example (s t : Set ℝ) : s ∩ t = t ∩ s := by
  ext x
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨ht, hs⟩
  · rintro ⟨ht, hs⟩
    exact ⟨hs, ht⟩

-- ### 像と逆像

example {α β : Type*} (f : α → β) (u v : Set β) :
    f ⁻¹' (u ∩ v) = f ⁻¹' u ∩ f ⁻¹' v := by
  ext x
  rfl

example {α β : Type*} (f : α → β) (s t : Set α) :
    f '' (s ∪ t) = f '' s ∪ f '' t := by
  ext y
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · left
      exact ⟨x, hx, rfl⟩
    · right
      exact ⟨x, hx, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · exact ⟨x, Or.inr hx, rfl⟩

-- ### 単射と全射

example : Function.Injective (fun x : ℝ => 2 * x + 1) := by
  intro a b h
  dsimp only at h
  linarith

-- ## 4.7　有限集合と有限和

-- ### 有限集合

/-- info: {0, 1, 2, 3, 4} -/
#guard_msgs in
#eval Finset.range 5
/-- info: 5 -/
#guard_msgs in
#eval (Finset.range 5).card
/-- info: 10 -/
#guard_msgs in
#eval ∑ i ∈ Finset.range 5, i

example (n : ℕ) (f g : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, (f i + g i)
      = ∑ i ∈ Finset.range n, f i + ∑ i ∈ Finset.range n, g i :=
  Finset.sum_add_distrib

-- ### 有限型

example : ∑ i : Fin 4, (i : ℕ) = 6 := by
  decide

-- ## 4.8　数の体系と「便宜上の値」

-- ### 全域関数と便宜上の値

example : (5 : ℕ) - 7 = 0 := by
  norm_num

example : (7 : ℕ) / 2 = 3 := by
  norm_num

example : (5 : ℤ) - 7 = -2 := by
  norm_num

example : (7 : ℝ) / 2 = 3.5 := by
  norm_num

example : (1 : ℝ) / 0 = 0 := by
  simp

example : Real.sqrt (-1) = 0 := by
  apply Real.sqrt_eq_zero_of_nonpos
  norm_num

example : Real.log 0 = 0 :=
  Real.log_zero

example : deriv (fun x : ℝ => |x|) 0 = 0 := by
  apply deriv_zero_of_not_differentiableAt
  exact not_differentiableAt_abs_zero

example : ∑' n : ℕ, (1 : ℝ) / n = 0 := by
  apply tsum_eq_zero_of_not_summable
  simpa using Real.not_summable_natCast_inv

-- ### 便宜上の値とのつきあい方

/-- info: @div_self : ∀ {G₀ : Type u_1} [inst : GroupWithZero G₀] {a : G₀}, a ≠ 0 → a / a = 1 -/
#guard_msgs in
#check @div_self
/-- info: @Real.sq_sqrt : ∀ {x : ℝ}, 0 ≤ x → √x ^ 2 = x -/
#guard_msgs in
#check @Real.sq_sqrt

-- ## 4.9　順序と不等式

-- ### 不等式の証明の方針

example (x : ℝ) : 0 < x ^ 2 + 1 := by
  positivity

example (x y c : ℝ) (hxy : x ≤ y) (hc : 0 ≤ c) : c * x ≤ c * y := by
  gcongr

example (a b c d : ℝ) (h₁ : a ≤ b) (h₂ : c ≤ d) : a + Real.exp c ≤ b + Real.exp d := by
  gcongr

example (x y : ℝ) : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by
  nlinarith [sq_nonneg (x - y)]

-- ## 4.10　極限の書き方

-- ### $\varepsilon$-$N$ 論法との関係

-- 表 4.6 の式が型検査を通ることの確認．
example (s : ℕ → ℝ) (a : ℝ) : Prop := Tendsto s atTop (𝓝 a)
example (f : ℝ → ℝ) (x₀ b : ℝ) : Prop := Tendsto f (𝓝[≠] x₀) (𝓝 b)
example (f : ℝ → ℝ) : Prop := Tendsto f atTop atTop
example (f : ℝ → ℝ) (x₀ b : ℝ) : Prop := Tendsto f (𝓝[>] x₀) (𝓝 b)
example (f : ℝ → ℝ) (x₀ b : ℝ) :
    Tendsto f (𝓝 x₀) (𝓝 b) ↔ ContinuousAt f x₀ ∧ b = f x₀ := by
  constructor
  · intro h
    have hb : b = f x₀ :=
      tendsto_nhds_unique (h.mono_left (pure_le_nhds x₀)) (tendsto_pure_nhds f x₀)
    subst hb
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact h

example (s : ℕ → ℝ) (a : ℝ) :
    Tendsto s atTop (𝓝 a) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, |s n - a| < ε := by
  rw [Metric.tendsto_atTop]
  simp only [Real.dist_eq]

-- ### 極限の定理を使う

example (s t : ℕ → ℝ) (a b : ℝ)
    (hs : Tendsto s atTop (𝓝 a)) (ht : Tendsto t atTop (𝓝 b)) :
    Tendsto (fun n => s n + t n) atTop (𝓝 (a + b)) :=
  hs.add ht

-- ## 4.11　補題を探す

-- ### 命名規則から推測する

/-- info: @mul_nonneg : ∀ {α : Type u_1} [inst : MulZeroClass α] {a b : α} [inst_1 : Preorder α] [PosMulMono α],
  0 ≤ a → 0 ≤ b → 0 ≤ a * b -/
#guard_msgs in
#check @mul_nonneg

-- ## 4.12　自動化タクティクの守備範囲

example (x : ℝ) (hx : x ≠ 0) : (x ^ 2 + x) / x = x + 1 := by
  field_simp

example : Continuous (fun x : ℝ => Real.sin (x ^ 2) + Real.exp x) := by
  fun_prop

-- ## 演習問題

/-- info: Continuous.mul.{u_1, u_2} {M : Type u_1} [TopologicalSpace M] [Mul M] [ContinuousMul M] {X : Type u_2}
  [TopologicalSpace X] {f g : X → M} (hf : Continuous f) (hg : Continuous g) : Continuous (f * g) -/
#guard_msgs in
#check Continuous.mul

example (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => f x * g x + f x) := by
  sorry

example {G H : Type*} [Group G] [Group H] (f : G →* H) (a : G) : f a⁻¹ = (f a)⁻¹ := by
  sorry

example {α : Type*} (s t u : Set α) : s ∩ (t ∪ u) = (s ∩ t) ∪ (s ∩ u) := by
  sorry

example {α β : Type*} (f : α → β) (u v : Set β) :
    f ⁻¹' (u ∪ v) = f ⁻¹' u ∪ f ⁻¹' v := by
  sorry

example (x : ℝ) : x / x = 1 ∨ x = 0 := by
  sorry

example (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : a ^ 3 ≤ b ^ 3 := by
  sorry

example (x : ℝ) : 0 ≤ x ^ 4 + x ^ 2 := by
  sorry

example (s : ℕ → ℝ) (a c : ℝ) (hs : Tendsto s atTop (𝓝 a)) :
    Tendsto (fun n => c * s n) atTop (𝓝 (c * a)) := by
  sorry

end Chapter04
