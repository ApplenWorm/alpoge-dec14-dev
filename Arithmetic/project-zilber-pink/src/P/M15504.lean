import P.M35171

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w172155
open Matrix w581521.L w581521.E.w590302 Module Filter NumberField
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 v734540 w202300 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (v921748 w943200)
open w926680 (w871141)
open A (w791763 w051035 w815327 w006465 w344644 w458773 w312257 w550453)
open B (w183225 w086941)
variable {l : ℕ} [Fact l.Prime] {D : w063846} {𝔱 V : w508236 D.n} {N d : ℕ} {z : w295602 D.n ℤ} {f : Polynomial ℤ}

theorem w881769 {A : w579530 D.n ℚ_[l]} {W : w427199 D.n ℚ_[l]} (u : IsUnit W) (h : W ∈ w006465 A) : W⁻¹ ∈ w006465 A := fun a m => by
  have e : A.map W.mulVecLin = A := Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨b, i, rfl⟩; exact h b i)
    (w248003.A.w562438 fun b _ => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 u).ne_zero)
  obtain ⟨b, i, rfl⟩ := e.ge m
  rwa [mulVecLin_apply, mulVec_mulVec, (w615437 u).2, one_mulVec]
theorem v791119 (w408590 : v512523) (w265582 : w413910) (w902116 : w802107) (st : w775030) (w695023 : w705103) (w176001 : w334611) {C : D.v410370} {k K : w870640} {y} (R : w878481 C k y) {U t B e ω}
    (G : w997872 D y U t B) (w093127 : w202300 D (v657442 D U)) (F : w107230 D U e) {p p'} {v : w793557 p} {v' : w793557 p'} {σ σ' : w239167 k} {E E' x x' w w' w123008 δ₀ δ' B₁ B₂ z' f' d'}
    (s : v.σ = σ) (s' : v'.σ = σ') (h : w346609 C y U t v E x w 𝔱 δ₀) (h' : w346609 C y U t v' E' x' w' w123008 δ') (T : w255866 D 𝔱 B₁ z f d)
    (T' : w255866 D w123008 B₂ z' f' d') (w032096 : w661643 D.L e (w368920 e 𝔱)) (ca' : w661643 D.L e (w368920 e w123008)) (w221971 : w368920 e w123008 = w368920 e (w123008 ⊓ v657442 D U)) {w036891 c₂ : ℕ}
    (w807418 : D.v699124 (v657442 D U) w036891) (ne : l ≠ p) (ne' : l ≠ p') (w145995 : ¬ l ∣ w036891) (nd : ¬ l ∣ d) (w269440 : l ^ (c₂ + 3) ∣ N) (cn : R.w915899 N σ' σ)
    (w059429 : ∀ W, w119390 p w W → w287700 c₂ (w076561 l (v657442 D U)) ((w076561 l 𝔱).map W.mulVecLin) (R.ϱ l σ)) (lv : v080436 p (3 * N)) (w517423 : v080436 p' (3 * N))
    {ν : v921748 l} {τ : w509195} (w685942 : ν.v821721 τ) (w975244 : τ ∈ w239167 K) (m₀ : w880135 D.L e (w368920 e 𝔱) (w368920 e 𝔱) τ ω 1) :
    w939421 D.L e (w871141 (w277309 (w (3 * N)).1)) ∧ w939421 D.L e (w871141 (w277309 (w' (3 * N)).1))⁻¹ ∧ ∃ τ ∈ w239167 K, ∃ g ∈ w300119 D.L e,
      w880135 D.L e (w368920 e 𝔱) (w368920 e w123008) τ ω ((w871141 (w277309 (w' (3 * N)).1))⁻¹ * g * w871141 (w277309 (w (3 * N)).1)) := by
  obtain ⟨s1, -, w624511⟩ := st D U y G.w336717.1.1
  obtain ⟨-, -, cm, -⟩ := w624511 e F
  have w585468 : l ^ 2 ∣ 3 * N := ((pow_dvd_pow _ (by omega)).trans w269440).mul_left _
  obtain ⟨W, w247127, w187560, w850106, -, w705478⟩ := v807956 w265582 st w902116 R G w093127 F s h ne ν.κ
  obtain ⟨W', -, v2, v3, w490815, w269817⟩ := v807956 w265582 st w902116 R G w093127 F s' h' ne' ν.κ
  obtain ⟨π, hπ⟩ := v424999 s1.1.2.1 w807418 w145995
  have w990987 := w615437 w187560.1.1.1
  have w333408 : ∀ a, W *ᵥ W⁻¹ *ᵥ a = a ∧ W⁻¹ *ᵥ W *ᵥ a = a := fun a => by simp only [mulVec_mulVec, w990987, one_mulVec, and_self]
  have w215066 := w881769 w187560.1.1.1 w850106
  have w942977 := w187560.v308409.mul v2
  obtain ⟨g, g1, g2⟩ := w176001 _ D.L _ ⟨_, D.mem⟩ _ π _ ((w076561 _ (w123008 ⊓ v657442 D U)).map (W⁻¹ * W').mulVecLin) (W⁻¹ * R.ϱ _ σ * W) (W⁻¹ * R.ϱ _ σ' * W)
    c₂ (w753228 T nd) hπ
    (w295108 ((v574921 st G h).2 _ ((T.ker _).1.2 (w567354 _)))) (fun a m => by
      obtain ⟨_, ⟨i, b, j, rfl⟩, q⟩ := w059429 W w247127 _ (w850106 a m)
      refine ⟨b, ⟨(w333408 b).2 ▸ w215066 _ i, (w227655 T).ge j⟩, ((w333408 (a - b)).2 ▸ w051035 (w596272 w187560.1).2 _).trans ?_⟩
      rw [mulVec_sub]
      refine q.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (w051035 (w596272 w187560.1).1 _)) (by positivity))
      rw [mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec, (w333408 _).1])
    ((w791763 (by positivity)).2 (by
      rw [← sub_mul, ← mul_sub]
      exact (w962180 (w596272 w187560.1).1 _).trans ((w110838 (w596272 w187560.1).2 _).trans (((w791763 (norm_nonneg _)).1 (w248003.B.w373167 cn _)).trans (w726870 w269440)))))
    (Submodule.map_le_iff_le_comap.2 (w942674 fun b m => mul_mem w215066 v3 _ (w266660 m.2))) (by
      rintro _ ⟨a, m, rfl⟩
      refine ⟨w942674 (S := LinearMap.eqLocus ((W⁻¹ * R.ϱ l σ' * W).mulVecLin ∘ₗ (W⁻¹ * W').mulVecLin) (W⁻¹ * W').mulVecLin) (fun b m => ?_) m, ?_⟩
      · simp only [LinearMap.mem_eqLocus, LinearMap.comp_apply, mulVecLin_apply, ← mulVec_mulVec, (w333408 _).1, w490815 b m.1]
      · rintro _ ⟨b, j, rfl⟩
        refine (w954675.w059037 w942977.1.1.2 a b).symm.trans ((congrArg _ ?_).trans (mulVec_zero _))
        refine w942674 (S := w595371 D.L a) (fun b j => w458773.2 ?_) j
        rw [w605519, w458773.1 (w942674 (S := w595371 D.L (w827376 b)) (fun a m => w458773.2 ?_) m), neg_zero]
        obtain ⟨-, _, _, _, _, _, -, i, -⟩ := h'
        rw [w582676, w310217, (i.tor.2.1 a).1 m.1 b j.1]; exact funext fun _ => Rat.cast_zero) (by
      rw [A.w562438 fun b _ j => eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 w942977.1.1.1).ne_zero j, w074426, w227655 T]
      refine (Submodule.finrank_mono (s := w076561 l (v657442 D U) ⊓ w076561 l 𝔱) (t := w076561 l (𝔱 ⊓ v657442 D U)) fun a m => w453790.2 fun φ => ⟨w453790.1 m.2 φ, w453790.1 m.1 φ⟩).trans ?_
      have i := Submodule.finrank_sup_add_finrank_inf_eq 𝔱 (v657442 D U)
      have j := Submodule.finrank_sup_add_finrank_inf_eq w123008 (v657442 D U)
      rw [(v574921 st G h).1, w695023 D _ _ _ _ _ _ _ _ _ _ T T'] at i
      rw [(v574921 st G h').1] at j
      rw [w074426]; omega)
  have gg : w161820 D.L ν.κ e g := w615930 g1 (w942674 (S := (w244176 ν.κ e).toSubmodule.comap (w447472 D.L _)) fun b m => by
    show Commute (ν.κ.mapMatrix (ad D.L _ (w827376 b))) e
    rw [w600122]
    refine cm _ (w344644.2 fun _ m' => (Submodule.span_le (p := (v015092 (v657442 D U)).comap (ad D.L ℂ (ν.κ ∘ w827376 b)).mulVecLin)).2 ?_ m')
    rintro _ ⟨a, i, rfl⟩
    show ad D.L ℂ (ν.κ ∘ w827376 b) *ᵥ v337716 (w729349 a) ∈ v015092 (v657442 D U)
    rw [← w433707 (κ := ν.κ), ← w601897]
    exact w063050 (hπ.2.2.2.2 _ (w266660 m) _ (w266660 i)))
  obtain ⟨x1, w838305⟩ := w705478 _ lv
  obtain ⟨w223984, y2⟩ := w269817 _ w517423
  rw [← w248003.B.w154936 ν.κ, ← w248003.B.w154936 ν.κ]
  refine ⟨x1.w877789, w336408 w223984.w877789, τ, w975244, _, mul_mem (mul_mem
    (w223984.w857745 w408590 v2 (norm_sub_rev W' _ ▸ y2 w585468)) (w187560.w857745 w408590 x1 (w838305 w585468))) ((x1.mul gg).w857745 w408590 x1 (by
      rw [← mul_sub_one]; exact (w110838 (w488112 _) _).trans (A.w993821 g1))), ?_⟩
  convert w555416 w685942 w032096 ca' w189272 m₀ (w942977.v308409.mul gg) (w221971 ▸ w414286 fun b m => ?_) using 1
  · rw [← w769529 w223984.1.1.1, mul_one, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 w187560.1.1.1)]
    simp only [← Matrix.map_mul, mul_assoc, (w615437 x1.1.1.1).2, mul_one, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 x1.1.1.1),
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 w223984.1.1.1)]
  · obtain ⟨a, i, j⟩ := g2.ge ⟨_, w266660 m, rfl⟩
    refine ⟨e *ᵥ (ν.κ ∘ a), ⟨_, w063050 ((w227655 T).le i.2), rfl⟩, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, (w942977.v308409.mul gg).w877789.2.1, ← mulVec_mulVec, ← v225854, ← mulVec_mulVec, show g *ᵥ a = _ from j,
      mulVecLin_apply, mulVec_mulVec, (w615437 w942977.1.1.1).2, one_mulVec, w433707]
end w581521.w248003.w172155
