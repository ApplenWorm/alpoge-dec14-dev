module
public import P.M96835
import P.M38925

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

section w645948
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 w359321 : w657597 M) (c c' : w569116 M)
theorem w583586 (z z' : M.F) (q : ℕ) : w459726 (z ⊞₂ z') q = w459726 z q ⊞₂ w768039 fun _ => z' := by
  rw [w459726, w459726, w656314]; simp only [w560912.w861523]
theorem w070130 (z z' : M.F) (q : ℕ) : dist (w459726 z q) (w459726 z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [w738349, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
theorem w596065 (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    w459726 (w281695 z z' t) q = w281695 (w459726 z q) (w459726 z' q) t := by
  rw [w459726, w459726, w459726, w636949 _ _ ht]; congr 1; funext i
  exact w318740 (w560912.w842354 ((i : ℕ) : ℝ)) z z' ht
theorem w569116.w212586 {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.v892529 p).v008408 = (c.v892529 p').v008408 := by
  refine w560912.w556583 _ fun a => ?_
  rw [w560912.w212221]
  show w322504.w553964 ((c.step a).v892529 p') = w322504.w553964 ((c.step a).v892529 p)
  rw [w657597.w453610 _ hp', w657597.w453610 _ hp]
theorem w569116.w609642 : 0 ≤ c.v201174 := integral_nonneg fun a => (c.step a).w609642
include hg
theorem w657597.w596960 (z : M.F) : Tendsto (fun q : ℕ => (w530770 (w459726 z q) (w560912.v777704 (𝔟.w324956 g q)) -
    w530770 (w459726 (0 : M.F) q) (w560912.v777704 (𝔟.w324956 g q))) / q) atTop (𝓝 (𝔟.v748064 g z)) := 𝔟.w318974 hg z
theorem w569116.w596960 (z : M.F) : Tendsto (fun q : ℕ => (w530770 (w459726 z q) (c.w324956 g hg q) -
    w530770 (w459726 (0 : M.F) q) (c.w324956 g hg q)) / q) atTop (𝓝 (c.v748064 g z)) :=
  (c.w046079 hg z).congr fun q => by rw [integral_div, ← (c.w628424 hg z q).2]
theorem w657597.w588048 {z : M.F} {R : ℕ} (hz : w327685 z R) : 𝔟.v748064 g z = 𝔟.w625229 g z R := 𝔟.w534824 hg hz
theorem w569116.w588048 {z : M.F} {R : ℕ} (hz : w327685 z R) : c.v748064 g z = c.w625229 g z R := by
  unfold w569116.v748064 w569116.w625229; congr 1; funext a; rw [(c.step a).w534824 hg hz]
theorem w657597.w527598 (z : M.F) :
    𝔟.v748064 g z = ∫ θ in (0 : ℝ)..1, 𝔟.v748064 g ((z.v933416 θ).v189190 1 0 one_pos) := 𝔟.w515362 hg z
theorem w657597.w179061 : 𝔟.v748064 g 0 = 0 := 𝔟.w895169 hg
theorem w657597.w142629 (z : M.F) (a : ℝ) : 𝔟.v748064 g (z.v933416 a) = 𝔟.v748064 g z + a * 𝔟.v857391 :=
  𝔟.w908084 hg hg (m := a * 𝔟.v857391) fun q => by rw [𝔟.w645846 hg]
theorem w657597.w058401 (S : M.Sub Unit) (z : M.F) : (w657597.const S).v748064 g z = w530770 (w560912.v777704 S) z := by
  simpa [w657597.w895169 _ hg] using w657597.w908084 (w657597.const S) (𝔠 := w657597.const S) hg hg (z := 0) (z' := z)
    (m := w530770 (w560912.v777704 S) z) fun q => by rw [w657597.w838609 hg, w657597.w314344, zero_add]
theorem w657597.v177768 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.v748064 g z ≤ 𝔟.v748064 g z' := 𝔟.w766881 hg h
theorem w657597.w499933 (w028456 : w359321 ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.v748064 g z - w359321.v748064 g z ≤ 𝔟.v748064 g z' - w359321.v748064 g z' := by
  have t := fun (𝔞 : w657597 M) (y : M.F) => 𝔞.w318974 hg y
  refine le_of_tendsto_of_tendsto' ((t 𝔟 z).sub (t w359321 z)) ((t 𝔟 z').sub (t w359321 z')) fun q => ?_
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [w657597.w891151 𝔟 w359321 (g := g) w028456 h q]) q.cast_nonneg
theorem w657597.w649538 {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.v748064 g' z = 𝔟.v748064 g z := by
  simpa using 𝔟.w908084 hg hg' (m := 0) fun q => by simp [𝔟.w227638 hg hg' h z q]
theorem w657597.w460896 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.v748064 g z = w530770 (w560912.v777704 (𝔟.v892529 (w110438 g))) z := by
  have hp : w110438 g ≠ 0 := fun h => hg (by
    simp only [w110438, Prod.mk_eq_zero, neg_eq_zero] at h; rw [Matrix.det_fin_two, h.1, h.2]; ring)
  obtain ⟨y, rfl⟩ : ∃ y : M.F, z = y.v933416 a :=
    ⟨z.v933416 (-a), by rw [w560912.w028171, neg_add_cancel, w560912.w352774]⟩
  simp only [w560912.w328518, sub_self] at h₀ h₁
  rw [w657597.w142629 hg 𝔟, 𝔟.w336376 hg (fun b hb => top_unique (h₀.symm.le.trans (y.anti hb)))
    (fun b hb => by simpa using h₁ (b + a) (by linarith)), w560912.w744319, w560912.w489059]
  show _ = _ + a * w322504.w553964 (𝔟.v892529 (w110438 g)); rw [w657597.w453610 _ hp]
set_option linter.unusedSectionVars false in
theorem w657597.w332658 (γ : GL (Fin 2) K) (z : M.F) : (𝔟.w091073 γ).v748064 (g * γ) z = 𝔟.v748064 g z := by
  simp only [w657597.v748064, w657597.w847364]
theorem w657597.w199524 {N : w322504.{0} K} (φ : M.tov747052.Hom N.tov747052)
    (hφ : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A) (z : M.F) :
    (𝔟.hom φ).v748064 g (w322504.w842033 φ hφ z) = 𝔟.v748064 g z := by
  simpa using 𝔟.w908084 (𝔠 := 𝔟.hom φ) hg hg (m := 0) fun q => by simp [𝔟.w266440 φ hφ z q]
omit hg in
theorem w657597.w932965 (Λ : w143928 K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).v748064 (w004295 s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.v748064 (w004295 (Λ.up 1 s)) z := by
  have hd : ∀ t : OnePoint K, (w004295 t).det ≠ 0 := fun t => by rw [w554659]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).w318974 (hd s) ((Λ.q : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m Λ.q_pos) tendsto_id))
    (((𝔟.w318974 (hd (Λ.up 1 s)) z).const_mul (Λ.q : ℝ)).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [Function.comp_def, w657597.w083448]
  push_cast
  field_simp
end w645948
end w904492
end w357961
