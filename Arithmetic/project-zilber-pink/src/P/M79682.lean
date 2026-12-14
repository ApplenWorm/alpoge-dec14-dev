import P.M36625
import P.M44305
import P.M64681
import P.M19001
import P.M02019

set_option autoImplicit false
noncomputable section
namespace w175273.w574571
open w581521 w892357
open w810138 (w478944 w300491)
open w228282.w642562 (w870640 w022064 ht w958780 w606481 w902915)
open w399838 (w123946 A w524132 w733626)
open w228282 (w868128)
open Module (finrank)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : w228282.Sub r} {B : w892357 g}

theorem w636724 {κ κ' : Type} [Fintype κ] [Fintype κ'] {x : κ → ℂ} {x' : κ' → ℂ} (h : x' ≠ 0) {d t}
    (a : w056784.w574571 (w022064 fun i : κ × κ' => x i.1 * x' i.2) d t) : w056784.w574571 (w022064 x) d t := by
  obtain ⟨j, t0⟩ := Function.ne_iff.1 h
  obtain ⟨k, _, y, hd, hy, hh⟩ := a
  exact ⟨k, _, fun i => y ((i.1, j), (i.2, j)), hd, fun i => (hy _).trans (mul_div_mul_right _ _ t0),
    le_trans (div_le_div_of_nonneg_right ((Finset.sum_map Finset.univ ⟨fun i : κ × κ => ((i.1, j), (i.2, j)), fun a b e =>
      Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e)⟩ fun i => Height.logHeight₁ (y i)).ge.trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ => Height.zero_le_logHeight₁ _)) (Nat.cast_nonneg _)) hh⟩
theorem w994502 (a : w481439) (b : w037870) (S : w911996) (hu : w228282.w642562.w886607 𝔲) {p : B.P r} {T N N₁} (pm : p ∈ B.X r) (w534253 : T ∈ w228282.v460018 (w228282.v482476 g 𝔲) p.1)
    (sz : w228282.w117227 (w228282.v482476 g 𝔲 ⊔ w902915 ⊥ T) N) (w570428 : B.E.w146679 (B.E.w245002 (B.v687841 p)) N₁) : w632472 M (v657442 M 𝔲 p) (N + N₁) := by
  have e1 : B.v687841 (T, p.2) = B.v687841 p := by
    obtain ⟨s, -, rfl⟩ := (((a.l.w556812 g r).2.2 _ pm.1).2.2.2.2.2 𝔲 hu).2.2.2.le w534253
    exact congrArg (fun τ => w234091.v780494 B.e (B.π τ) p.2) (Matrix.ext fun i j => by simp [w228282.v918804, w228282.v394629])
  obtain ⟨U, u1, w780697, w991243⟩ := (((v286093.w410494 b.lv b.w924829 b.w497427 b.w599009 b.alg _ 3 _ _ _ three_pos dvd_rfl (Z.v080436.w462446 (S.C B.E)) rfl).2 _ (w144755 pm)).2.2 _).1 w570428
  obtain ⟨w247127, w187560⟩ := w439676 a.l hu pm.1 w534253 (w228282.w642562.w519241 a.l w228282.w642562.w643279 w534253.1).1 le_rfl
  have w850106 := ((b.w497427 _ _ _ (w747705.w405687 (b.w924829 _ _ _ (w747705.w405687 u1)).2.2.2.2.1)).2.1 U (w747705.w405687 u1)
    fun y m => ⟨m.1, w747705.w627527 (sInf_le u1.2) m.2⟩).2 w780697.le
  refine ⟨(_, U), (T, p.2), ⟨w247127, e1 ▸ u1⟩, ⟨w228282.w622667 sz (by omega), N₁, by omega, w991243⟩, ?_⟩
  simp only [v657442, v460018, w240665, w187560, w850106, e1]
theorem w324288 (fl : w399838.K.w663842) {R : ℕ} (b : w524132 R) (k : w870640) [NumberField k] : ∃ (K : w870640) (_ : NumberField K), k ≤ K ∧
    (∀ z, w123946 R z → z ∈ K) ∧ finrank ℚ K ≤ finrank ℚ k * A 1 R := by
  obtain ⟨-, -, ζ, -, w662402, w337609, -, w833574⟩ := fl R {z | w123946 R z} b fun _ u => u
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {z : ℂ | w123946 R z}) :=
    w337609 ▸ IntermediateField.adjoin.finiteDimensional w662402.tower_top
  haveI := w228282.w580425.w086941 (IntermediateField.adjoin ℚ {z : ℂ | w123946 R z})
  exact ⟨k ⊔ _, w228282.w580425.w086941 _, le_sup_left, fun z u => le_sup_right (a := k) (IntermediateField.subset_adjoin ℚ {z : ℂ | w123946 R z} u),
    (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ w833574.1)⟩
theorem w506249 {b c e : ℕ} (w774495 : w524132 b) (h : e ≤ b) (h' : c ≤ A 1 b) : ∃ n ≤ A 20 b, ∀ X : ℝ, 2 ≤ X →
    0 ≤ X ^ e + b * (X * c) ^ b ∧ X ^ e + b * (X * c) ^ b ≤ X ^ n :=
  have : b ≤ b := le_rfl
  ((w868128.v011996.pow e).add ((w868128.const b).mul ((w868128.v011996.mul (w868128.const c)).pow b))).v651521 (by
    repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495)

theorem w791791 (a : w481439) (b : w037870) (fl : w399838.K.w663842) (X : w228282.w205746.Ext) (w656176 : w056784.w638137) (lc : w056784.L.w727173) : w837530.w948981 w837530.w536742 w837530.w052837 := by
  intro F S w322294 mk g M lv i f R h p pm d t ar
  replace pm : p ∈ i.B.X i.r := pm
  have w779923 := w322294.w779923.tow265480
  have w595790 : 65536 ≤ R := h.2.1.1
  have w528889 : w524132 (F R) := w595790.trans (w837530.w576097 w779923 R).le
  have w166225 : w399838.v080436 3 R := ⟨three_pos, dvd_rfl, by omega⟩
  have n1 := i.𝒟.model.ne _ pm.1
  have w570428 := ((S.C i.B.D).base M lv.1
    ((Nat.dvd_factorial three_pos (le_trans (by omega) (w299695.w633640 8 (g + 65536)))).trans lv.2)).1.model.ne _ pm.2
  obtain ⟨N, n, T, w534253, sz⟩ := w056784.L.w640786 a.G a.l a.b X a.h0 w656176 lc g M
    ⟨lv.1, (Nat.factorial_dvd_factorial (w299695.w848451 (by norm_num) _)).trans lv.2⟩ _ _ i.𝒟 R h.1 p.1 pm.1 d t (w636724 w570428 ar)
  obtain ⟨k, _, y, hd, hy, hh⟩ := ar
  obtain ⟨K, _, w456038, w475049, w303567⟩ := w324288 fl w528889 k
  obtain ⟨h1, h2⟩ := w661369 n1 w570428 (P := (· ∈ k)) fun j => Set.mem_of_eq_of_mem (hy j).symm (y j).2
  obtain ⟨N₁, c1, c2⟩ := w322294.w040329 _ _ 3 R h.2.2.2.1 (w322294.w597550 _) w166225 _ _ (w144755 pm) (w978364 K fun j => w483594 a.G K fun σ s => by
    have q : ∀ {κ : Type} {v : κ → ℂ}, v ≠ 0 → (∀ i, w022064 v i ∈ k) → w478944 (fun i => σ (v i)) v := fun n u =>
      w958780 (fun z => n (funext fun i => by simpa using congrFun z i)) (funext fun i => (s _ (w456038 (u i))).symm.trans (map_div₀ σ _ _))
    obtain ⟨u, hu⟩ := mk g M lv i f R h σ (fun z u => s z (w475049 z u)) p p ⟨pm, pm, w544126 σ (q n1 h1) (q w570428 h2)⟩
    exact (congrFun (w606481 (((S.C i.B.E).ex 3 σ three_pos dvd_rfl (s _ (w475049 _ (w322294.nm.nm _ 3 R h.2.2.2.1 w166225).ζ))).2 _ _ _ hu
      ((S.C i.B.E).wf _ _ _ _ hu).2.2.1)) j).symm)
  refine ⟨N + N₁, ?_, w994502 a b S i.𝒟.symm pm w534253 sz c2⟩
  obtain ⟨m, m1, w066881⟩ := w506249 w528889 ((w837530.w978724 (k := 45) (by omega) (by omega)).trans
    ((w837530.w599283 (m := 1) (n := 9) (by omega) R).trans (w779923.le R))) le_rfl
  have t0 : 0 ≤ t := (w228282.w642562.w552000 y).trans hh
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have w915672 : (N₁ : ℝ) ≤ F R * (d * A 1 (F R)) ^ F R := by
    exact_mod_cast c1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (w303567.trans (Nat.mul_le_mul_right _ hd)) _))
  have w838305 : (2 : ℝ) ≤ d + t + 2 := le_add_of_nonneg_left (add_nonneg d0 t0)
  rw [Nat.cast_add]
  exact (add_le_add n (w915672.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg d0 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right t0).trans (le_add_of_nonneg_right zero_le_two)) (Nat.cast_nonneg _)) _)
      (Nat.cast_nonneg _)))).trans ((w066881 _ w838305).2.trans (pow_le_pow_right₀ (one_le_two.trans w838305) (m1.trans (w399838.w693945.w620359 w779923 (by decide)))))
end w175273.w574571
