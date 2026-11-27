/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/

-- 『実践 Lean 言語入門』第 12 章　線形代数
-- 本書に掲載したコードです．
-- `sorry` は演習問題で読者が埋める箇所です．
-- 解答例は LeanBook/answers/ にあります．

-- ## 12.2　行列の計算

-- ### 行列を書く

import Mathlib
set_option linter.missingDocs false

namespace Chapter12

/-- info: !![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℚ -/
#guard_msgs in
#check !![(1 : ℚ), 2; 3, 4]

example : (!![(1 : ℚ), 2; 3, 4]) 0 1 = 2 :=
  rfl

-- ### 積と行列式

/-- info: !![2, 1; 4, 3] -/
#guard_msgs in
#eval !![(1 : ℚ), 2; 3, 4] * !![0, 1; 1, 0]
/-- info: -2 -/
#guard_msgs in
#eval Matrix.det !![(1 : ℚ), 2; 3, 4]

example : !![(1 : ℚ), 2; 3, 4] * !![0, 1; 1, 0] = !![2, 1; 4, 3] := by
  simp

example : Matrix.det !![(1 : ℚ), 2; 3, 4] = -2 := by
  simp [Matrix.det_fin_two]
  norm_num

/-- info: @Matrix.det_fin_two : ∀ {R : Type u_1} [inst : CommRing R] (A : Matrix (Fin 2) (Fin 2) R),
  A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 -/
#guard_msgs in
#check @Matrix.det_fin_two

-- ### 逆行列

example : !![(1 : ℚ), 2; 3, 4] * !![-2, 1; 3 / 2, -1 / 2] = 1 := by
  simp [Matrix.one_fin_two]
  norm_num

/-- info: @Matrix.mul_nonsing_inv : ∀ {n : Type u_1} {α : Type u_2} [inst : Fintype n] [inst_1 : DecidableEq n]
  [inst_2 : CommRing α] (A : Matrix n n α), IsUnit A.det → A * A⁻¹ = 1 -/
#guard_msgs in
#check @Matrix.mul_nonsing_inv

-- ### 行列についての一般的な定理

example (A B : Matrix (Fin 2) (Fin 2) ℝ) : (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

example (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (A * B).transpose = B.transpose * A.transpose :=
  Matrix.transpose_mul A B

-- ## 12.3　ベクトル空間と線形写像

-- ### 核と像

section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

example (f : V →ₗ[K] W) (v : V) : v ∈ LinearMap.ker f ↔ f v = 0 :=
  LinearMap.mem_ker

example (f : V →ₗ[K] W) (w : W) : w ∈ LinearMap.range f ↔ ∃ v, f v = w :=
  LinearMap.mem_range

example (f : V →ₗ[K] W) : Function.Injective f ↔ LinearMap.ker f = ⊥ :=
  LinearMap.ker_eq_bot.symm

example (f : V →ₗ[K] W) : Function.Surjective f ↔ LinearMap.range f = ⊤ :=
  LinearMap.range_eq_top.symm

-- ### 線形写像を定義する

end

/-- 第 1 成分への射影． -/
def proj₁ (K : Type*) [Field K] : K × K →ₗ[K] K where
  toFun := fun p => p.1
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

example (K : Type*) [Field K] (p : K × K) : p ∈ LinearMap.ker (proj₁ K) ↔ p.1 = 0 := by
  rw [LinearMap.mem_ker]
  rfl

-- ## 12.4　次元と固有値

-- ### 次元

example : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
  simp

-- ### 次元定理

example {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K V] (f : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range f) + Module.finrank K (LinearMap.ker f)
      = Module.finrank K V :=
  LinearMap.finrank_range_add_finrank_ker f

-- ### 固有値

/-- info: @Matrix.aeval_self_charpoly : ∀ {R : Type u_1} [inst : CommRing R] {n : Type u_2} [inst_1 : DecidableEq n]
  [inst_2 : Fintype n] (M : Matrix n n R), (Polynomial.aeval M) M.charpoly = 0 -/
#guard_msgs in
#check @Matrix.aeval_self_charpoly

-- ## 12.5　例題：単射な線形変換は全射である

-- ### 補題を探す

/-- info: finrank_bot : ∀ (R : Type u_1) (M : Type u_2) [inst : Semiring R] [inst_1 : AddCommMonoid M] [inst_2 : Module R M]
  [Nontrivial R], Module.finrank R ↥⊥ = 0 -/
#guard_msgs in
#check @finrank_bot
/-- info: @Submodule.eq_top_of_finrank_eq : ∀ {K : Type u_1} {V : Type u_2} [inst : DivisionRing K] [inst_1 : AddCommGroup V]
  [inst_2 : Module K V] [FiniteDimensional K V] {S : Submodule K V}, Module.finrank K ↥S = Module.finrank K V → S = ⊤ -/
#guard_msgs in
#check @Submodule.eq_top_of_finrank_eq

-- ### 証明を書く

theorem surjective_of_injective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (hf : Function.Injective f) :
    Function.Surjective f := by
  have hker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.mpr hf
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, finrank_bot, add_zero] at hdim
  have hrange : LinearMap.range f = ⊤ := Submodule.eq_top_of_finrank_eq hdim
  exact LinearMap.range_eq_top.mp hrange

/-- info: @LinearMap.injective_iff_surjective : ∀ {K : Type u_1} {V : Type u_2} [inst : DivisionRing K] [inst_1 : AddCommGroup V]
  [inst_2 : Module K V] [FiniteDimensional K V] {f : V →ₗ[K] V}, Function.Injective ⇑f ↔ Function.Surjective ⇑f -/
#guard_msgs in
#check @LinearMap.injective_iff_surjective

-- ## 演習問題

example : !![(1 : ℚ), 1; 0, 1] * !![1, 1; 0, 1] = !![1, 2; 0, 1] := by
  sorry

example : Matrix.det !![(2 : ℚ), 1; 5, 3] = 1 := by
  sorry

/-- 2 つの成分の和． -/
def sumMap (K : Type*) [Field K] : K × K →ₗ[K] K where
  toFun := fun p => p.1 + p.2
  map_add' := sorry
  map_smul' := sorry

example (K : Type*) [Field K] : Function.Surjective (sumMap K) := by
  sorry

example {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) :
    LinearMap.ker f ≤ LinearMap.ker (g ∘ₗ f) := by
  sorry

example {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (hf : Function.Surjective f) :
    Function.Injective f := by
  sorry

end Chapter12
