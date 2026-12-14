import P.M82571
import P.M67588
import P.M63792

set_option autoImplicit false
noncomputable section
namespace w399838.w424436.w195599
open w581521 Matrix w060607 K K.P w581521.L w581521.LT w581521.LT.A w581521.w243304.w830886 w581521.w933418.w959494 Submodule
open w581521.Lie (w290982 w059037)
open w581521.Top (w559729)
variable {D : w063846} {𝔱 : w508236 D.n} {F G : Sc} {R n r j : ℕ} {L : w148367 n} {E E₀ : w559729}

theorem v990159 (c : D.w481399 𝔱 = 𝔱) (a) : a ∈ 𝔱 ↔ ∀ b ∈ 𝔱, ad D.L ℚ a *ᵥ b = 0 :=
  (SetLike.ext_iff.1 c a).symm.trans (L.w860166.trans (forall₂_congr fun b _ => by rw [w605519, neg_eq_zero]))
theorem w569679 : w841100 := fun D 𝔱 y h c => by
  classical
  have a := v990159 c
  obtain ⟨I, _, β, χ, e, s⟩ := w821038 h a
  refine ⟨fun x => ⟨fun k => w871585 a fun t u => (k t u).trans (zero_smul _ _), fun k t u => (w261691 a (w783293.2 u) k).trans
    (zero_smul ℂ x).symm⟩, fun x _ => v049065 β fun j _ => subset_span ⟨fun t => if u : t ∈ 𝔱 then χ ⟨_, w783293.2 u⟩ j else 0, fun t u => by
      simp only [dif_pos u]; exact e ⟨_, w783293.2 u⟩ j⟩, fun l x w d => ⟨fun t u => (w313531 (t := w729349 t) (connectedComponentIn_subset _ _ h.1)
    (w369817 ((w442634 _ _).trans ((w261691 a (w021289.2 h.2.2) (w783293.2 u)).trans (funext fun _ => rfl))))).1 d (w t u), fun m x' w' => ?_⟩⟩
  obtain ⟨j, p, q⟩ : ∃ j, β.repr x j ≠ 0 ∧ β j ∉ v015092 𝔱 := by
    by_contra! k
    exact m (v049065 β k)
  have k : ∀ z, (∀ t ∈ 𝔱, ad D.L ℂ (v337716 (w729349 t)) *ᵥ z = l t • z) → ∃ r : ℂ, r • β j = z := fun z b => mem_span_singleton.1
    (v049065 β fun i o => by_contra fun v => ((s j).resolve_left q i fun o => v (o ▸ mem_span_singleton_self _)).elim fun t g => g (by
      have f : ∀ (t : v015092 𝔱) i, (β.coord i ∘ₗ (B D.L).flip (β i)) t = χ t i := fun t i => by simp [e]
      rw [← f, ← f]
      exact w121806 (V := LinearMap.eqLocus _ _).2 (fun u d => (f ⟨_, w783293.2 d⟩ j).trans (((w210605 β (e ⟨_, w783293.2 d⟩) (w u d) p).trans
        (w210605 β (e ⟨_, w783293.2 d⟩) (b u d) o).symm).trans (f ⟨_, w783293.2 d⟩ i).symm)) t.2))
  obtain ⟨⟨u, rfl⟩, v, rfl⟩ := And.intro (k x w) (k x' w')
  exact ⟨v / u, by rw [smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul d)]⟩

section
variable {s : K.Sc} {x y : ℂ} {v w : w295602 n ℂ}
theorem up {i : ℕ} (h : w123946 (s.v836415 i) x) (l : i ≤ j := by omega) : w123946 (s.v836415 j) x := w758391 h (s.up l)
theorem v665522 (h : w123946 (s.v836415 j) x) (h' : w123946 (s.v836415 j) y) : w123946 (s.v836415 (j + 1)) (x * y) := w758391 (w722621 h h' (v224196 (s.w774495 j))) (s.v512875 j 4)
theorem v132842 (h : w123946 (s.v836415 j) x) (h' : w123946 (s.v836415 j) y) : w123946 (s.v836415 (j + 1)) (x + y) := w758391 (w467931 h h' (v224196 (s.w774495 j))) (s.v512875 j 4)
variable (c : v721114 L (s.v836415 0))
include c
theorem v409239 (h : w734571 (s.v836415 j) v) (h' : w734571 (s.v836415 j) w) : w123946 (s.v836415 (j + 2)) (∑ k, v k * w k) :=
  w758391 (w430289 (((Finset.card_fin n).trans_le c.1).trans s.up) fun k _ => v665522 (h k) (h' k)) (s.v512875 _ 4)
theorem w537118 (h : w734571 (s.v836415 j) v) : w943200 (s.v836415 (j + 2)) (ad L ℂ v) := fun p q => by
  rw [ad, Matrix.sum_apply]
  exact v409239 c h fun k => up (w511838 (c.2 k p q) (v224196 (s.w774495 0)))
theorem w131807 (h : w734571 (s.v836415 j) v) (h' : w734571 (s.v836415 j) w) : w734571 (s.v836415 (j + 4)) (B L v w) := fun p => v409239 c (w537118 c h p) fun k => up (h' k)
end
theorem fin (h : w961495 F G) (b : w524132 R) (j : ℕ) (l : j ≤ 99 := by omega) : (w601798 h.1 b).v836415 j ≤ G R := ((w601798 h.1 b).up l).trans (h.2 R)

theorem w886870 (h : w961495 F G) (lin : w013658 F) (w520274 : w121271 F) : w766331 G := fun D R 𝔱 y l x E ⟨b, c⟩ a z u m w => by
  have x0 : x ≠ 0 := fun e => m (e ▸ zero_mem _)
  let s := w601798 h.1 b
  have cd : ∀ j, Fintype.card (Fin D.n) ≤ s.v836415 j := fun j => ((Fintype.card_fin _).trans_le c.1).trans (s.up j.zero_le)
  have q : ∀ t, w734571 R t → w943200 (s.v836415 2) (ad D.L ℂ (v337716 (w729349 t))) := fun t v => w537118 (s := s) (j := 0) c fun k => w174985 (Rat.castHom ℂ) (v k)
  have p : ∀ t ∈ 𝔱, w734571 R t → w123946 (s.v836415 3) (l t) := fun t o v => (s.v639272 2).symm ▸ (w520274 _ _ (s.w774495 2) (cd 2)).2 _ _ x (q t v) x0 (w t o).1
  refine ⟨fun t o v => w758391 (p t o v) (fin h b 3), ?_⟩
  let M : Matrix ({t // t ∈ 𝔱 ∧ w734571 R t} × Fin D.n) (Fin D.n) ℂ := of fun i k => ad D.L ℂ (v337716 (w729349 i.1.1)) i.2 k +
    l i.1.1 * (if i.2 = k then -1 else 0 : ℤ)
  have e : ∀ v, M *ᵥ v = 0 ↔ ∀ t ∈ 𝔱, w734571 R t → ad D.L ℂ (v337716 (w729349 t)) *ᵥ v = l t • v := fun v => by
    simp [M, funext_iff, mulVec, dotProduct, add_mul, Finset.sum_add_distrib, add_neg_eq_zero]
  obtain ⟨v, ⟨v1, v2, v3⟩, v0⟩ : ∃ v ∈ {y | M *ᵥ y = 0 ∧ w734571 (F (s.v836415 5)) y ∧ ∀ j, y j ∈ E}, v ≠ 0 := by
    by_contra! k
    exact x0 ((span_eq_bot.2 k).le (((lin _ _ _ M 0 E (s.w774495 5) (cd 5) (fun i k => v132842 (up (q _ i.1.2.2 _ _)) (v665522 (p _ i.1.2.1 i.1.2.2)
      (w511838 (by split_ifs <;> simp [v224196 (s.w774495 3) (k := 1)]) (v224196 (s.w774495 3))))) fun _ => w031921 (v224196 (s.w774495 5))).1 fun i => ⟨zero_mem _,
      fun k => add_mem (w825297 (fun _ => SubfieldClass.ratCast_mem E _) _ _) (mul_mem (w _ i.1.2.1).2 (intCast_mem E _))⟩).1 x
      ((e x).2 fun t o _ => (w t o).1)))
  have k : ∀ t ∈ span ℚ {x ∈ 𝔱 | w734571 R x}, ∃ c : ℂ, B D.L (w512442 _ t) x = c • x ∧ B D.L (w512442 _ t) v = c • v := fun t o => by
    induction o using span_induction with
    | mem t o => exact ⟨_, w962482 t ▸ (w t o.1).1, w962482 t ▸ (e v).1 v1 t o.1 o.2⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ f g =>
      obtain ⟨⟨c, f⟩, d, g⟩ := And.intro f g
      exact ⟨c + d, by simp [f, g, add_smul]⟩
    | smul d _ _ f =>
      obtain ⟨c, f⟩ := f
      exact ⟨d * c, by simp only [map_smul, ← Rat.cast_smul_eq_qsmul ℂ d (w512442 _ _), LinearMap.smul_apply, f, smul_smul, and_self]⟩
  obtain ⟨d, rfl⟩ := ((w569679 D 𝔱 y a z).2.2 l x (fun t o => (w t o).1) x0).2 m v fun t o => by
    obtain ⟨c, f, g⟩ := k t (u o)
    rw [w962482] at f g
    exact smul_left_injective ℂ x0 (f.symm.trans (w t o).1) ▸ g
  exact ⟨d, left_ne_zero_of_smul v0, fun i => w758391 (v2 i) ((s.v639272 5).ge.trans (fin h b 6)), v3⟩

theorem v563462 {J U} {A : w290879 r} (P : w290982 L J E A U) {s : Fin r → ℂ} (s0 : ∀ i, s i ≠ 0)
    (m : ∀ i k, (s i • P.e i) k ∈ E₀ ∧ ((s i)⁻¹ • P.f i) k ∈ E₀) :
    ∃ P' : w290982 L J E₀ A U, P'.μ = P.μ ∧ ∀ i, P'.e i = s i • P.e i ∧ P'.f i = (s i)⁻¹ • P.f i := by
  have b : ∀ (c d : ℂ) x y, w059037 L ℂ (c • x) (d • y) = (c * d) • w059037 L ℂ x y := fun c d x y => by
    rw [w059037, w758509, smul_mulVec, mulVec_smul, smul_smul, w059037]
  have h : ∀ i, w059037 L ℂ (s i • P.e i) ((s i)⁻¹ • P.f i) = w059037 L ℂ (P.e i) (P.f i) := fun i => by
    rw [b, mul_inv_cancel₀ (s0 i), one_smul]
  refine ⟨⟨fun i => s i • P.e i, fun i => (s i)⁻¹ • P.f i, fun i => star (s i) * P.c i * s i, P.μ, P.w133764, fun i =>
    ⟨smul_ne_zero (s0 i) (P.mem i).1, m i, ?_⟩, fun i k => ⟨?_, fun d => ?_⟩, fun σ i => ?_, fun σ i k => ?_, ?_,
    fun W a u σ i k => ?_⟩, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · rw [star_smul, (P.mem i).2.2, mul_smul, smul_inv_smul₀ (s0 i), mul_smul]
  · rw [h, w059037, mulVec_smul, smul_comm (A i k)]; exact congrArg _ (P.rel i k).1
  · rw [b, (P.rel i k).2 d, smul_zero]
  · rw [w988095, w059037, mulVec_smul, smul_comm _ (σ _)]; exact congrArg _ (P.w375690 σ i)
  · rw [h, h, P.tor]
  · simpa only [w988095, fun (W : Submodule ℂ (w295602 n ℂ)) (σ : w509195) i => W.smul_mem_iff (x := σ ∘ P.e i) ((map_ne_zero σ).2 (s0 i))]
      using P.gen
  · rw [w988095, b]
    exact W.smul_mem _ (P.w001567 W a (fun i => ⟨(W.smul_mem_iff (s0 i)).1 (u i).1, (W.smul_mem_iff (inv_ne_zero (s0 i))).1 (u i).2⟩) σ i k)

theorem rep (h : w961495 F G) (w072722 : w766331 F) : w007165 G := fun D R J E r A U P 𝔱 E₀ c a z u v w => by
  let s := w601798 h.1 c.1
  have t := w881442 P
  have : ∀ i, ∃ d : ℂ, d ≠ 0 ∧ ∀ k, (w123946 (G R) ((d • P.e i) k) ∧ w123946 (G R) ((d⁻¹ • P.f i) k)) ∧ (d • P.e i) k ∈ E₀ ∧ (d⁻¹ • P.f i) k ∈ E₀ :=
    fun i => by
    choose! l l1 w079641 using fun a m => w a m i
    obtain ⟨r1, -, r2⟩ := w569679 D 𝔱 J a z
    have w166225 : ∀ a ∈ 𝔱, B D.L (v337716 (w729349 a)) (P.f i) = -l a • P.f i := fun a m => by
      have := congrArg (S w391106) (w079641 a m)
      rw [← w532108, w474321, w434389, w768669, t.w302158, map_smul, w527429, (r2 l _ w079641 (t.e0 i)).1 a m, smul_comm (-l a)] at this
      exact smul_right_injective _ (t.v130047 i) this
    have e0 : P.e i ∉ v015092 𝔱 := fun m => smul_ne_zero two_ne_zero (t.e0 i) ((t.v273172 i).symm.trans (w261691 (v990159 z) ((r1 _).1 fun a m => by
      rw [← w532108, w707046, w166225 a m, w532108 (v337716 _), w079641 a m]; simp) m))
    have w085608 : P.f i ∉ v015092 𝔱 := fun m => e0 (by rw [← w566658 (P.e i), t.w302158]; exact w259228 w391106 _ (smul_mem _ _ m))
    obtain ⟨-, d, d0, d1, d2⟩ := w072722 D R 𝔱 J l _ E₀ c a z u e0 fun a m => ⟨w079641 a m, l1 a m⟩
    obtain ⟨-, d', w761428, w282388, w376859⟩ := w072722 D R 𝔱 J (-l) _ E₀ c a z u w085608 fun a m => ⟨w166225 a m, neg_mem (l1 a m)⟩
    replace d1 : w734571 (s.v836415 1) (d • P.e i) := d1
    replace w282388 : w734571 (s.v836415 1) (d' • P.f i) := w282388
    obtain ⟨j, o⟩ := Function.ne_iff.1 (t.e0 i)
    have q : ∀ k, (d⁻¹ • P.f i) k = ((d • P.e i) j + (d • P.e i) j) * (B D.L (B D.L (d • P.e i) (d' • P.f i)) (d • P.e i) j)⁻¹ *
        (d' • P.f i) k := fun k => by
      replace o : P.e i j ≠ 0 := o
      simp only [map_smul, LinearMap.smul_apply, t.v273172, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    refine ⟨d, d0, fun k => ⟨⟨w758391 (d1 k) (fin h c.1 1), ?_⟩, d2 k, ?_⟩⟩ <;> rw [q]
    · exact w758391 (v665522 (v665522 (up (v132842 (d1 j) (d1 j))) (w128281 (w131807 c.2 (w131807 c.2 d1 w282388) (fun k => up (d1 k)) j))) (up (w282388 k)))
        (fin h c.1 _)
    · exact mul_mem (mul_mem (add_mem (d2 j) (d2 j)) (inv_mem (w231743.w059037 (w231743.w059037 d2 w376859) d2 j))) (w376859 k)
  choose d d0 d1 using this
  obtain ⟨P', p, q⟩ := v563462 P d0 fun i k => (d1 i k).2
  exact ⟨P', ⟨le_trans v (IntermediateField.adjoin.mono _ _ _ fun _ a => ⟨a.1, w758391 a.2 (fin h c.1 0)⟩), fun i =>
    ⟨(q i).1 ▸ fun k => (d1 i k).1.1, (q i).2 ▸ fun k => (d1 i k).1.2⟩⟩, p, fun i => ⟨_, (q i).1, by
      rw [(q i).2, smul_inv_smul₀ (d0 i)]⟩⟩
end w399838.w424436.w195599
