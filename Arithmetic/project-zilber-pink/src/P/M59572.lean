import P.M68534
import P.M14600
import P.M72224

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w248003.w172155.N
open Matrix w581521.L w581521.E.w590302 Module Filter
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 v734540 w202300)
open w209888 hiding v921748 v893965 w565168
open w608183 (v921748 w943200)
open w926680 (w871141)
open A (w791763 w051035 w815327 w006465 w344644 w312257 w550453)
variable {n l p : ℕ} [Fact l.Prime] {L : w148367 n} {κ : ℚ_[l] →+* ℂ} {e g₀ ω : w427199 n ℂ} {g g' W : w427199 n ℚ_[l]} {U : w508236 n}
  {a b : w295602 n ℚ_[l]} {𝔰 w361065 w626516 : w579530 n ℂ}
variable {D : w063846} {𝔱 V : w508236 D.n} {N d E : ℕ} {z t : w295602 D.n ℤ} {f : Polynomial ℤ} {C : D.v410370} {k : w870640} {y x : w295602 D.n ℝ}
variable {v : w793557 p} {w : ℕ → w473129 D.n} {δ₀ : w427199 D.n ℚ} {e : w427199 D.n ℂ}
theorem tor (ta : w878625) (D : w063846) : ∃ c, ∀ {C : D.v410370} {y V t p} {v : w793557 p} {E x w 𝔱 δ₀}, w346609 C y V t v E x w 𝔱 δ₀ →
    𝔱 ≤ v657442 D V ⊔ D.w481399 V ∧ ∃ N z f d, N ≤ (E + 2) ^ c ∧ w255866 D 𝔱 N z f d := (ta D).imp fun c h _ _ _ _ _ _ _ _ _ _ _ ⟨_, _, _, _, _, _, _, k, s⟩ =>
  let ⟨N, p, q⟩ := k.reg.2
  let ⟨z, f, d, u⟩ := h _ _ _ N k.tor.1 (Submodule.ext fun b => w860166.trans (k.tor.2.1 b).symm) k.reg.1 q k.tor.2.2
  ⟨s.2.1.trans (sup_le_sup_left inf_le_left _), _, z, f, d, Nat.pow_le_pow_left (by omega) _, u⟩
theorem v807956 (w265582 : w413910) (st : w775030) (w902116 : w802107) (R : w878481 C k y) {σ : w239167 k} (G : w997872 D y V t N) (w093127 : w202300 D (v657442 D V)) (F : w107230 D V e)
    (s : v.σ = σ) (h : w346609 C y V t v E x w 𝔱 δ₀) (ne : l ≠ p) (κ : ℚ_[l] →+* ℂ) : ∃ W, w119390 p w W ∧ w161820 D.L κ e W ∧
      W ∈ w006465 (w076561 l (v657442 D V)) ∧ (∀ a ∈ 𝔱, R.ϱ l σ *ᵥ W *ᵥ w827376 a = W *ᵥ w827376 a) ∧ ∀ M, v080436 p M → w161820 D.L κ e (v734540 (w277309 (w M).1)) ∧
        (l ^ 2 ∣ M → ‖W - v734540 (w277309 (w M).1)‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) := by
  obtain ⟨w042049, r₀, γ, c, e', δ, m, k, u⟩ := h
  obtain ⟨W, w247127, w187560, -, -, w850106⟩ := w265582 D C _ y R σ p v r₀ γ c E e' x w 𝔱 δ₀ δ w042049 (s ▸ m) k l ne
  have hm := fun M q => ((w229411 D 3).2 _ (((w229411 D 3).1 _).1 (k.w555095 M q).1).1).2.2.1
  have h1 : ∀ M, v080436 p M → ∀ a ∈ v657442 D V, w277309 (w M).1 *ᵥ a ∈ v657442 D V := fun M q => by
    rw [← ((w902116 D).choose_spec y V t N G w093127).2.2.1]
    refine (Submodule.span_le (p := (D.w107538 _).comap (w277309 (w M).1).mulVecLin)).2 ?_
    rintro _ ⟨a, i, b, j, rfl⟩
    exact Submodule.subset_span ⟨_, (u.2.2.1 M q).2 a i, _, (u.2.2.1 M q).2 b j, w954675.w059037 (hm M q) a b⟩
  have h2 : ∀ M, v080436 p M → w161820 D.L κ e (v734540 (w277309 (w M).1)) := fun M q => ⟨w815327.2 ⟨w473014 (Rat.castHom ℚ_[l]) (hm M q), w488112 _, _,
    (map_mul (v083616 ℚ_[l]) _ _).symm.trans ((congrArg _ (w619373 (w M)).1).trans (map_one _)), w488112 _⟩, show Commute (Matrix.map _ κ) e by
      rw [B.w154936]; exact ((st D V y G.w336717.1.1).2.2 e F).2.2.2.2.2 _ (k.w555095 M q).1 (h1 M q)⟩
  exact ⟨W, w247127, ⟨w187560, w344757 w247127 v.hp.1 w042049 ne _ fun M q => (h2 M q).2⟩, w344757 w247127 v.hp.1 w042049 ne _ fun M q => w111245 (h1 M q), w850106,
    fun M q => ⟨h2 M q, fun d => ((w791763 (norm_nonneg _)).1 (w247127 M q)).trans (w726870 d)⟩⟩
end w581521.w248003.w172155.N
namespace w581521.w248003.w172155.N
open Matrix w581521.L w581521.E.w590302 Module Filter NumberField
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 v734540 w202300 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (v921748 w943200)
open w926680 (w871141)
open A (w791763 w051035 w815327 w006465 w344644 w458773 w312257 w550453)
open B (w183225 w086941)
variable {l : ℕ} [Fact l.Prime] {D : w063846} {𝔱 V : w508236 D.n} {N d : ℕ} {z : w295602 D.n ℤ} {f : Polynomial ℤ}
theorem v574921 {C : D.v410370} {y t p} {v : w793557 p} {E x w δ₀} (st : w775030) (G : w997872 D y V t N) (h : w346609 C y V t v E x w 𝔱 δ₀) :
    𝔱 ⊔ v657442 D V = v657442 D V ⊔ w525304 D V t ∧ ∀ a ∈ 𝔱, ∀ b ∈ v657442 D V, ad D.L ℚ a *ᵥ b ∈ v657442 D V := by
  obtain ⟨-, _, _, _, _, _, -, k, u⟩ := h
  obtain ⟨s1, s2, -⟩ := st D V y G.w336717.1.1
  refine ⟨le_antisymm (sup_le u.2.1 le_sup_left) (sup_le le_sup_right (le_sup_of_le_left fun c m => (k.tor.2.1 c).2 fun a i => ?_)),
    fun a i b j => ?_⟩ <;> obtain ⟨s, p, c', q, rfl⟩ := Submodule.mem_sup.1 (u.2.1 i) <;> rw [w512220, add_mulVec]
  · rw [w860166.1 (s2.ge m.1) s p, G.w524655.2.2 c' q c m.2, add_zero]
  · rw [w605519 c', w860166.1 (s2.ge q.1) b j, neg_zero, add_zero]; exact s1.1.2.1 s p b j

end w581521.w248003.w172155.N
namespace w581521.w248003.w172155.N
open Matrix w581521.L w581521.E.w590302 Module Filter NumberField
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 v734540 w202300 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (v921748 w943200)
open w926680 (w871141)
open A (w791763 w051035 w815327 w006465 w344644 w458773 w312257 w550453)
open B (w183225 w086941)
variable {l : ℕ} [Fact l.Prime] {D : w063846} {𝔱 V : w508236 D.n} {N d : ℕ} {z : w295602 D.n ℤ} {f : Polynomial ℤ}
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
end w581521.w248003.w172155.N
namespace w581521.w248003.w172155.N
open Matrix w581521.L w581521.E.w590302 Module Filter NumberField
open w692049 (w793557 w277309 w962158 v080436)
open E (w870640 v734540 w202300 w722121)
open w209888 hiding v921748 v893965 w565168
open w608183 (v921748 w943200)
open w926680 (w871141)
open A (w791763 w051035 w815327 w006465 w344644 w458773 w312257 w550453)
open B (w183225 w086941)
variable {n l : ℕ} [Fact l.Prime] {D : w063846} {C : D.v410370} {k : w870640} {y : w295602 D.n ℝ} {R : w878481 C k y} {σ : w239167 k}
variable (R) in
def w486039 (U : w508236 D.n) (t : w295602 D.n ℤ) (e : w427199 D.n ℂ) (K : w870640) (𝔰 : w579530 D.n ℂ) (N : ℕ) (s : w239167 k) (ω : w427199 D.n ℂ) : Prop :=
  ∀ p (v : w793557 p) (σ : w239167 k) E x w 𝔱 δ₀ M, v.σ = σ → s⁻¹ * σ ∈ B.K R N → w346609 C y U t v E x w 𝔱 δ₀ → v080436 p M → N ∣ M →
    w939421 D.L e (w871141 (w277309 (w M).1))⁻¹ ∧ ∃ τ ∈ w239167 K, ∃ g ∈ w300119 D.L e, w880135 D.L e 𝔰 (w368920 e 𝔱) τ ω ((w871141 (w277309 (w M).1))⁻¹ * g * 1)
theorem v122109 (w731930 : w140276) (ap : w394847) (w300016 : w637285) (w408590 : v512523) (w265582 : w413910) (w902116 : w802107) (st : w775030) (ta : w878625) (sl : w792789) {U t B₀ e 𝔰 ω} {K K' : w870640}
    (rk : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ U, w827376 x ∈ v056009 l C k y) (G : w997872 D y U t B₀) (w093127 : w202300 D (v657442 D U)) (F : w107230 D U e) (w032096 : w661643 D.L e 𝔰)
    (m : ω ∈ w247045 D.L e 𝔰) (fd : FiniteDimensional ℚ K') (w219224 : K ≤ K') (eK : ∀ i j, e i j ∈ K') (w821985 : ∀ ν ∈ v728589 D.L e 𝔰, ∀ i, ν i ∈ K') {r : ℕ}
    (w228715 : 0 < r) : ∃ l, l.Prime ∧ ¬ l ∣ r ∧ ∀ G₀ : Subgroup (w239167 k), G₀.index ≠ 0 → ∃ j, ∃ s ∈ G₀, w486039 R U t e K 𝔰 (l ^ j) s ω := by
  obtain ⟨w942729, -, -, sc, w510753, -⟩ := (st D U y G.w336717.1.1).2.2 e F
  obtain ⟨l, _, ν, τ, a₀, w361065, w797567, w193343, w685942, m₀, z₀, g₀, i₀, t₀⟩ := (w731930 D.n).choose_spec D.L e 𝔰 (w084195 D.mem) w942729 w032096 ω m K' r fd w228715 eK w821985
  obtain ⟨a, w173738, m₁, z₁⟩ : ∃ a : w295602 D.n ℚ_[l], ‖a‖ ≤ 1 ∧ ν.κ ∘ a ∈ w361065 ∧ ∀ b, e *ᵥ b = b → ad D.L ℂ (ν.κ ∘ a) *ᵥ b = 0 → b ∈ w361065 := by
    obtain ⟨j, hj⟩ := (v952861 (l := l) ‖a₀‖ one_pos).exists
    refine ⟨(l : ℚ_[l]) ^ j • a₀, by rw [norm_smul, norm_pow]; exact hj.le, w152959 (κ := ν.κ) _ a₀ ▸ w361065.smul_mem _ m₀, fun b p q => z₀ b p ?_⟩
    rw [w152959, w758509, smul_mulVec] at q
    exact (smul_eq_zero.1 q).resolve_left ((map_ne_zero _).2 (pow_ne_zero _ w702372))
  choose e' he using fun i j => w193343 _ (eK i j)
  obtain rfl : e = (of e').map ν.κ := Matrix.ext fun i j => (he i j).symm
  generalize of e' = π at *
  obtain ⟨V, w575652⟩ : ∃ V : w579530 D.n ℚ_[l], ∀ b, b ∈ V ↔ π.map ν.κ *ᵥ (ν.κ ∘ b) = ν.κ ∘ b := ⟨LinearMap.eqLocus π.mulVecLin .id, fun b => by
    rw [← v225854]; exact ν.κ.injective.comp_left.eq_iff.symm⟩
  have w119351 : ∀ b, π *ᵥ b ∈ V := fun b => by rw [w575652, v225854, mulVec_mulVec, w942729.1]
  have sV : Lie.Sub D.L V := fun a p b q => by
    rw [w575652, Lie.w059037, w601897, mulVec_mulVec, ← w942729.2.2.1 _ ((w575652 a).1 p), ← mulVec_mulVec, (w575652 b).1 q]
  have A₀ := w823837 i₀
  obtain ⟨s₀, p₀, e₀⟩ := t₀.1.ge m₁
  have w828161 : a ∈ V := by rw [w575652, ← e₀]; exact w795882 A₀ ((w032096.1 _).1 p₀).1
  have w596686 : ∀ b ∈ V ⊓ w595371 D.L a, ν.κ ∘ b ∈ w361065 := fun b q => z₁ _ ((w575652 b).1 q.1) ((w601897 _ _).symm.trans (w450000.2 q.2))
  obtain ⟨β, w747348, hβ⟩ := v989340 (sV a w828161) fun x p q => by
    have i := w336408 A₀
    have j : g₀⁻¹ *ᵥ (ν.κ ∘ a) = s₀ := by rw [← e₀, mulVecLin_apply, mulVec_mulVec, (w615437 A₀.1).2, one_mulVec]
    have u : ∀ x ∈ V, (ad D.L ℂ s₀ * π.map ν.κ) *ᵥ g₀⁻¹ *ᵥ (ν.κ ∘ x) = g₀⁻¹ *ᵥ (ν.κ ∘ (ad D.L ℚ_[l] a *ᵥ x)) := fun x p => by
      rw [← mulVec_mulVec, w795882 i ((w575652 x).1 p), w601897, w341145 i ((w575652 a).1 w828161) ((w575652 x).1 p), j]
    have := w145443 (w032096.2 s₀ p₀) (x := g₀⁻¹ *ᵥ (ν.κ ∘ x)) (by rw [u x p, u (ad D.L ℚ_[l] a *ᵥ x) (sV a w828161 x p), w450000.2 q, mulVec_zero])
    exact w450000.1 (eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 i.1).ne_zero ((u x p).symm.trans this))
  obtain ⟨x₀, w382937, ex⟩ : a ∈ (Submodule.span ℚ_[l] {a | ∃ g, w435135 D.L (R.ϱ l g) a}).map π.mulVecLin := by
    letI := ν.κ.toAlgebra
    refine E7.w638625 (B := ℂ) (w414286 (U := U) (fun b q => ?_) (w510753.ge ⟨_, (w575652 a).1 w828161⟩))
    rw [← w433707 (κ := ν.κ)]
    refine (Submodule.mem_comap (f := (π.map ν.κ).mulVecLin)).1 (w449900 _ ?_ (rk l b q))
    rintro _ ⟨o, p, u, g, c, ⟨ρ, f, mk⟩, lm, w112488, rfl⟩
    obtain ⟨z, hz⟩ := sc o p
    rw [Submodule.mem_comap, mulVecLin_apply, v225854, B.w154936, mulVec_mulVec, hz, smul_mulVec, ← v225854]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨c, Submodule.subset_span ⟨⟨ρ, w183225.2 f⟩,
      v999886 (R := R) (σ := ⟨ρ, w183225.2 f⟩) mk lm ▸ w112488⟩, rfl⟩, rfl⟩)
  refine ⟨l, Fact.out, w797567, fun G₀ w899098 => ?_⟩
  have := w575353 (l := l)
  obtain ⟨s, ms, δ, d0, hs⟩ := ap _ D.L l ⟨_, D.mem⟩ _ (R.ϱ l) G₀ (B.w488808 R l) w899098 x₀ w382937 (‖(l : ℚ_[l])‖ ^ 3 / (β ^ 4 * (‖π‖ + 1))) (by positivity)
  obtain ⟨j, w630743, w367541⟩ := ((v952861 (l := l) 1 d0).and (eventually_ge_atTop 2)).exists
  refine ⟨j, s, ms, fun p v σ E x w 𝔱 δ₀ M w743629 cn h lv w069117 => ?_⟩
  obtain ⟨W, -, w187560, -, w392929, w705478⟩ := v807956 w265582 st w902116 R G w093127 F w743629 h (fun q : l = p => (Fact.out : l.Prime).ne_one ((Nat.coprime_self l).1
    (Nat.Coprime.coprime_dvd_left ((dvd_pow_self l (by omega)).trans w069117) (q ▸ lv.2.2)))) ν.κ
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, ca', -⟩ := sl D U y _ 𝔱 _ z f d G.w336717.1.1 F T le
  obtain ⟨a', c, w112488, c0, w206491⟩ := hs _ (B.w488808 R l σ) fun i i' => ((B.w873735.2 cn l i i').trans (w726870 dvd_rfl)).trans (by linarith)
  obtain ⟨g, g1, g2⟩ := w300016 _ D.L l ⟨_, D.mem⟩ V β a w828161 _ (w119351 a') sV w747348 w173738 (fun b q b' q' => w450000.1 (by
    obtain ⟨u, u1, w780697⟩ := t₀.1.ge (w596686 b q)
    obtain ⟨u', w991243, u4⟩ := t₀.1.ge (w596686 b' q')
    refine (w601897 (κ := ν.κ) _ _).trans ?_
    rw [← w780697, ← u4]
    exact (w341145 A₀ ((w032096.1 _).1 u1).1 ((w032096.1 _).1 w991243).1).symm.trans (by rw [((w032096.1 _).1 w991243).2 _ u1, mulVec_zero]))) hβ (by
    rw [← ex, mulVecLin_apply, ← mulVec_sub]
    rw [lt_div_iff₀ (by positivity)] at w206491
    nlinarith [mul_le_mul_of_nonneg_left (A.w645121 π (a' - x₀)) (by positivity : 0 ≤ β ^ 4), mul_nonneg (norm_nonneg (a' - x₀))
      (by positivity : 0 ≤ β ^ 4)])
  have w991681 := fun g (g1 : w403459 D.L V g) => w615930 (κ := ν.κ) g1 fun b q => show Commute (ν.κ.mapMatrix _) _ from
    w600122 ν.κ b ▸ w942729.2.2.1 _ ((w575652 b).1 q)
  obtain ⟨x1, w838305⟩ := w705478 M lv
  have w990987 := w615437 w187560.1.1.1
  rw [← B.w154936 ν.κ]
  refine ⟨w336408 x1.w877789, τ, w183225.2 fun b q => let ⟨c, u⟩ := w193343 b (w219224 q); u ▸ w685942 c, _, mul_mem (mul_mem (x1.w857745 w408590 w187560 (norm_sub_rev W _ ▸
    w838305 ((pow_dvd_pow _ w367541).trans w069117))) ((w991681 g g1).w857745 w408590 (w991681 1 A.w720245) (A.w993821 g1))) i₀, ?_⟩
  convert w555416 w685942 w032096 ca' A₀ t₀ (w187560.v308409.mul (w991681 g g1)) (w414286 fun b q => ?_) using 1
  · rw [← w769529 x1.1.1.1, mul_one, inv_one, mul_one, ← mul_assoc, ← Matrix.map_mul, ← Matrix.map_mul, ← mul_assoc, ← mul_assoc,
      (w615437 x1.1.1.1).2, one_mul]
  obtain ⟨a'', rfl⟩ : ∃ b, a' = W *ᵥ b := ⟨W⁻¹ *ᵥ a', by rw [mulVec_mulVec, w990987.1, one_mulVec]⟩
  have u1 : a'' ∈ w076561 l 𝔱 := (w227655 T).le (w458773.2 (by
    have := w276812 w112488 (w392929 _ ((T.ker _).1.2 (w567354 _)))
    rw [w758509, smul_mulVec, smul_eq_zero_iff_right c0, ← w954675.w059037 w187560.1.1.2] at this
    rw [w605519, eq_zero_of_mulVec_eq_zero ((isUnit_iff_isUnit_det _).1 w187560.1.1.1).ne_zero this, neg_zero]))
  have w780697 : ∀ b, ν.κ ∘ (π *ᵥ W *ᵥ b) = W.map ν.κ *ᵥ π.map ν.κ *ᵥ (ν.κ ∘ b) := fun b => by
    rw [v225854, v225854, mulVec_mulVec, mulVec_mulVec, w187560.w877789.2.1]
  have w991243 := fun b (q : b ∈ w076561 l 𝔱) => (ca'.1 _).1 ⟨_, w063050 (κ := ν.κ) q, rfl⟩
  obtain ⟨c', i, j'⟩ := g2.ge ⟨w119351 (W *ᵥ w827376 b), w450000.1 ((w601897 (κ := ν.κ) _ _).trans (by
    rw [w780697, w780697]
    exact (w341145 w187560.w877789 (w991243 _ u1).1 (w991243 _ (w266660 q)).1).symm.trans ((congrArg _ ((w991243 _ (w266660 q)).2 _ ⟨_, w063050 u1, rfl⟩)).trans
      (mulVec_zero _))))⟩
  refine ⟨_, w596686 c' i, ?_⟩
  rw [mulVecLin_apply, ← v225854, ← mulVec_mulVec, show g *ᵥ c' = _ from j', v225854, w780697, mulVec_mulVec, w769529 w187560.1.1.1, (w615437 w187560.w877789.1).2,
    one_mulVec, w433707]

theorem w938558 (w731930 : w722121 → w140276) (ap : w394847) (w300016 : w637285) (w408590 : v512523) (w083718 : w970650) (wf : v855993) (w265582 : w413910) (w902116 : w802107) (st : w775030) (ta : w878625) (sl : w792789)
    (S : w911996) : w951947 S := by
  refine fun ch rk ty D => ⟨0, fun k y R U t B₀ w919495 G e K G₀ F fd w899098 => ?_⟩
  by_cases h : ∃ p, ∃ v : w793557 p, ∃ E x w 𝔱 δ₀, w346609 (S.C D) y U t v E x w 𝔱 δ₀
  swap
  · exact ⟨1, 1, one_mem _, one_pos, fun p v _ E x w 𝔱 δ₀ _ _ _ q => (h ⟨p, v, E, x, w, 𝔱, δ₀, q⟩).elim⟩
  obtain ⟨_, _, _, _, _, 𝔱, _, h⟩ := h
  obtain ⟨le, _, z, f, d, -, T⟩ := (tor ta D).choose_spec h
  obtain ⟨-, w032096, -, -, w772004, sF⟩ := sl D U y e 𝔱 _ z f d G.w336717.1.1 F T le
  have w942729 := ((st D U y G.w336717.1.1).2.2 e F).1
  obtain ⟨⟨Ω, -, w802905, w511153⟩, -⟩ := (wf D.n).choose_spec D.L e _ (w084195 D.mem) w942729 w032096
  haveI := (w397363 T).1
  have key : ∀ r > 0, ∃ P > 0, P.Coprime r ∧ ∀ G₀ : Subgroup (w239167 k), G₀.index ≠ 0 → ∃ N j, N ∣ P ^ j ∧ ∃ s ∈ G₀,
      ∀ ω ∈ Ω, w486039 R U t e K (w368920 e 𝔱) N s ω := by
    clear w511153
    induction Ω using Finset.cons_induction with
    | empty => exact fun r _ => ⟨1, one_pos, by simp, fun G₀ _ => ⟨1, 0, dvd_rfl, 1, one_mem _, by simp⟩⟩
    | cons ω Ω _ ih =>
      intro r w575353
      obtain ⟨l, lp, w797567, a⟩ := v122109 (R := R) (w731930 ch) ap w300016 w408590 w265582 w902116 st ta sl (rk D y k U w919495 G.w336717.1) G (ty D U y G.w336717.1).1 F w032096 (w802905 (Finset.mem_cons_self _ _))
        inferInstance (le_sup_right : K ≤ _ ⊔ K) (fun i j => le_sup_left (b := K) (w772004 i j)) (fun ν m i => le_sup_left (b := K) (sF ν m i)) w575353
      obtain ⟨P, P0, cp, b⟩ := ih (fun _ m => w802905 (Finset.mem_cons_of_mem m)) (r * l) (Nat.mul_pos w575353 lp.pos)
      have w828684 := Nat.mul_pos lp.pos P0
      refine ⟨l * P, w828684, (lp.coprime_iff_not_dvd.2 w797567).mul_left cp.coprime_mul_right_right, fun G₀ w899098 => ?_⟩
      obtain ⟨j, g, w894435, hg⟩ := a _ (Subgroup.index_inf_ne_zero w899098 (B.w957964 R w828684).1)
      obtain ⟨N, i, w225860, s, ms, hs⟩ := b _ (Subgroup.index_inf_ne_zero w899098 (B.w957964 R (pow_pos lp.pos j)).1)
      obtain ⟨u, v, e⟩ := Nat.isCoprime_iff_coprime.2 ((cp.coprime_mul_left_right.pow i j).coprime_dvd_left w225860)
      have p1 := zpow_mem (w900923 w894435.2 (Nat.pos_of_dvd_of_pos w225860 (pow_pos P0 i)) (w225860.trans (pow_dvd_pow_of_dvd (dvd_mul_left P l) i))) u
      have p2 := zpow_mem (w900923 w894435.2 (pow_pos lp.pos j) (pow_dvd_pow_of_dvd (dvd_mul_right l P) j)) v
      have w042049 : g = (g ^ N) ^ u * (g ^ l ^ j) ^ v := by
        rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul, ← _root_.zpow_add, mul_comm _ u, mul_comm _ v, e, zpow_one]
      refine ⟨l ^ j * N, j + i, pow_add (l * P) j i ▸ mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_right l P) j) (w225860.trans
        (pow_dvd_pow_of_dvd (dvd_mul_left P l) i)), s * (g ^ N) ^ u, G₀.mul_mem ms.1 (zpow_mem (G₀.pow_mem w894435.1 N) u), fun ω' m p v σ E x w 𝔱 δ₀ M q c h lv w069117 => ?_⟩
      generalize (g ^ N) ^ u = a₁ at *
      rcases Finset.mem_cons.1 m with rfl | m
      · refine hg p v σ E x w 𝔱 δ₀ M q ?_ h lv ((dvd_mul_right _ _).trans w069117)
        rw [w042049]
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem p2) ((inferInstance : (B.K R _).Normal).conj_mem' _ ms.2 a₁)) (B.w755441 (dvd_mul_right _ _) c)
      · exact hs ω' m p v σ E x w 𝔱 δ₀ M q (by simpa [mul_assoc] using mul_mem p1 (B.w755441 (dvd_mul_left _ _) c)) h lv ((dvd_mul_left _ _).trans w069117)
  obtain ⟨P, P0, -, a⟩ := key 1 one_pos
  obtain ⟨N, j, w225860, s, ms, hs⟩ := a G₀ w899098
  exact ⟨N, s, ms, Nat.pos_of_dvd_of_pos w225860 (pow_pos P0 j), fun p v σ E x w w123008 δ₀ q n c h => fin w083718 w942729 w032096 w511153 fun ω m =>
    ⟨w189272, hs ω m p v σ E x w w123008 δ₀ _ q (B.w873735.1 c) h (w043570 v.hp.1 h.1 n) (dvd_mul_left _ _)⟩⟩

end w581521.w248003.w172155.N
