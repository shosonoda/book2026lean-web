/-
Copyright (c) 2026 Sho Sonoda. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sho Sonoda
-/
/-
# 第 12 章　演習問題の解答

第 12 章「線形代数」の演習問題の解答例です．

**演習 12.1**　本文と同じく，`simp` で成分を計算します．
残った数値の等式は `norm_num` で示します．
-/
import LeanBook.practice.chapter12

namespace Chapter12.Answers

example : !![(1 : ℚ), 1; 0, 1] * !![1, 1; 0, 1] = !![1, 2; 0, 1] := by
  simp
  norm_num

/-
**演習 12.2**　$2 \cdot 3 - 1 \cdot 5 = 1$ です．
-/

example : Matrix.det !![(2 : ℚ), 1; 5, 3] = 1 := by
  simp [Matrix.det_fin_two]
  norm_num

/-
**演習 12.3**　和を保つことと，スカラー倍を保つことを示します．
どちらも，成分を取り出してから，体の中の等式として示します．
-/

/-- 2 つの成分の和． -/
def sumMap (K : Type*) [Field K] : K × K →ₗ[K] K where
  toFun := fun p => p.1 + p.2
  map_add' := by
    intro p q
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  map_smul' := by
    intro c p
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    ring

/-
**演習 12.4**　任意の $y$ は，組 $(y, 0)$ の像です．
-/

example (K : Type*) [Field K] : Function.Surjective (sumMap K) := by
  intro y
  use (y, 0)
  simp [sumMap]

/-
**演習 12.5**　$f(v) = 0$ ならば，$g(f(v)) = g(0) = 0$ です．
-/

example {K U V W : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : U →ₗ[K] V) (g : V →ₗ[K] W) :
    LinearMap.ker f ≤ LinearMap.ker (g ∘ₗ f) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv ⊢
  rw [LinearMap.comp_apply, hv, map_zero]

/-
**演習 12.6**　全射なので，像は全体 `⊤` です．
次元定理から，核の次元は 0 です．
次元が 0 の部分空間は `⊥` なので，核は `⊥` です．
核が `⊥` であることは，単射であることと同値です．
-/

example {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (hf : Function.Surjective f) :
    Function.Injective f := by
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf
  have hdim := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top] at hdim
  have hker0 : Module.finrank K (LinearMap.ker f) = 0 := by omega
  have hker : LinearMap.ker f = ⊥ := Submodule.finrank_eq_zero.mp hker0
  exact LinearMap.ker_eq_bot.mp hker

end Chapter12.Answers
