import P.M33559
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.w413174
open Matrix w581521.L v011509 IsLocalRing
open w692049 (w555103)
open w380013 (w193074)
variable {n l : ℕ} {H : w555103 n l} {Λ Λ' : v574918 l} {ν μ : Fin l → ℤ} {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : w193074 p ε K F)
  {g b : w427199 n K} {ϱ w457498 : w427199 n F}
variable (H) in
def w393002 : Prop := ∀ Λ, ∀ g ∈ G H Λ E.O.toSubring, ((List.range ε).map fun j => g.map (E.τ ^ j : F ≃+* F)).prod = 1 →
  ∃ k ∈ G H Λ E.O.toSubring, ∃ ν, k * g = H.w857491 ν E.ζ * k.map E.τ
variable (H) in
def w150140 : Prop := ∀ Λ, ∀ g ∈ G H Λ E.W.toSubring, ∃ h ∈ G H Λ E.W.toSubring, h * g = h.map E.σ
theorem w785121 (a) (h : a ∈ E.W.toSubring) : E.σ a ∈ E.W.toSubring := (E.int _).1 (E.w670872.1 a ▸ (E.iso _).1.2 ((E.int a).2 h))
theorem w779472 (g : w427199 n K) : (g.map E.σ).map E.ι = (g.map E.ι).map E.s := Matrix.ext fun _ _ => (E.w670872.1 _).symm
theorem w873598 (g : w427199 n K) : (g.map E.ι).map E.τ = g.map E.ι := Matrix.ext fun _ _ => (E.w670872.2.2.2.2.2.2.1 _).2 ⟨_, rfl⟩
theorem v184954 : Units.map (E.s : F →+* F) E.v = 1 * E.v := Units.ext (E.w670872.2.1.trans (one_mul _).symm)
theorem w951289 : Units.map (E.τ : F →+* F) E.v = E.ζ * E.v := Units.ext E.w670872.2.2.1
theorem w440286 : Units.map (E.σ : K →+* K) E.ϖ = E.ϖ := Units.ext (show E.σ E.ϖ.1 = _ by rw [E.w630540.2.2.1, map_natCast])
theorem w337659 (ν) : (H.w857491 ν E.v).map E.s = H.w857491 ν E.v := (w956639 (E.s : F →+* F) ν _).trans (by rw [v184954, one_mul])
theorem w568511 (ν) : (H.w857491 ν E.v).map E.τ = H.w857491 ν E.ζ * H.w857491 ν E.v := (w956639 (E.τ : F →+* F) ν _).trans (by rw [w951289, w019502])
theorem w994034 (ν) : (H.w857491 ν E.ϖ).map E.σ = H.w857491 ν E.ϖ := (w956639 (E.σ : K →+* K) ν _).trans (by rw [w440286])
theorem w035341 : w731930 H ν E (g.map E.σ) = (w731930 H ν E g).map E.s := by simp only [w284523, Matrix.map_mul, w337659, w779472]
variable (γ : w207723 H E.W.toSubring)
include γ
theorem v168626 {c} (u : IsUnit (c.factorial : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : w427199 _ O), 2 ≤ q →
    v364617 c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → Lie.v298013 H.L θ → (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ) : w150140 H E := fun Λ g a => by
  obtain ⟨M, m, rfl⟩ := v011509.w036939 γ.d.two a
  have := E.w630540.1.1
  have := E.w619158.1
  have := E.w619158.2.2.1
  obtain ⟨y, w223984, y2⟩ := h Λ E.W (((E.σ : K →+* K).comp E.W.subtype).codRestrict E.W fun a => w785121 E _ a.2) p 1
    E.w630540.2.2.2.2.1.two_le (w035940 u) (fun a => (w620971 E.w630540.1 _).2 (w437977 E (r := ε - 1) (by
      have := ((E.iso _).2.2 ((E.int _).2 a.2)).1
      rw [E.w670872.1, ← map_pow, ← map_sub, div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← _root_.zpow_neg_one] at this
      rwa [map_mul, ← _root_.zpow_neg_one, w012720, mul_right_comm, ← Units.val_mul, ← _root_.zpow_add, mul_comm,
        show (ε : ℤ) * -1 + (ε - 1) = -1 by ring]) (by omega))) ⟨isUnit_one, w762015⟩
    (fun i j f => by rw [show i = j from by_contra fun z => f (one_apply_ne z)]) M m
  rw [mul_one, one_mul] at y2
  exact ⟨_, w498036 γ.d.two w223984, (map_mul _ _ _).symm.trans (congrArg E.W.toSubring.subtype.mapMatrix y2)⟩
theorem w892324 {c} (u : IsUnit (c.factorial : E.W.toSubring)) (u' : IsUnit (ε : E.W.toSubring)) (h : ∀ Λ (O : Type) [CommRing O]
    [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ),
    v364617 c (⊤ : Subring O) → IsUnit (e : O) → IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 →
    (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O), ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 →
    ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.w857491 ν ζ * k.map τ) : w393002 H E := fun Λ g a b => by
  obtain ⟨M, m, rfl⟩ := v011509.w036939 (w443908 E γ).d.two a
  have := E.w619158.2.1
  have := E.w619158.2.2.2
  obtain ⟨τ, t1⟩ : ∃ τ : E.O →+* E.O, ∀ a, (τ a).1 = E.τ a :=
    ⟨((E.τ : F →+* F).comp E.O.subtype).codRestrict E.O fun a => (E.iso _).2.1.2 a.2, fun _ => rfl⟩
  have t2 : ∀ (j : ℕ) a, ((τ ^ j) a).1 = (E.τ ^ j : F ≃+* F) a := fun j a => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', pow_succ']; exact (t1 _).trans (congrArg _ ih)
  obtain ⟨ζ, w617143⟩ : ∃ ζ : E.Oˣ, Units.map (E.O.subtype : E.O →* F) ζ = E.ζ := ⟨⟨⟨_, (w207709 E).1⟩, ⟨_, (w207709 E).2⟩,
    Subtype.ext E.ζ.mul_inv, Subtype.ext E.ζ.inv_mul⟩, rfl⟩
  have w020316 : ζ ^ ε = 1 := Units.map_injective (f := (E.O.subtype : E.O →* F)) Subtype.val_injective (by
    rw [map_pow, w617143, map_one, E.w670872.2.2.2.2.2.1])
  obtain ⟨k, w456038, ν, w475049⟩ := h Λ E.O τ ε ζ (w035940 (map_natCast (w215264 E) _ ▸ u.map (w215264 E) :)) (map_natCast (w215264 E) _ ▸ u'.map (w215264 E) :)
    ⟨by rw [← map_pow, ← Units.val_pow_eq_pow_val, w020316, Units.val_one, map_one], fun i f => E.w670872.2.2.2.2.2.2.2 i (by
      rw [← map_pow, ← sub_eq_zero, ← map_one (residue E.O), ← map_sub, residue_eq_zero_iff, w620971 E.w630540.2.1] at f
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← w617143])⟩ w020316
    (RingHom.ext fun a => Subtype.ext ((t2 ε a).trans (by rw [E.w670872.2.2.2.2.1]; rfl))) (fun a => (w620971 E.w630540.2.1 _).2 (by
      have := ((E.iso _).2.2 a.2).2.1
      rwa [div_eq_inv_mul, ← Units.val_inv_eq_inv_val, ← t1] at this)) M m
    (map_injective Subtype.val_injective (show E.O.subtype.mapMatrix _ = E.O.subtype.mapMatrix _ by
      rw [map_list_prod, List.map_map, map_one, ← b]
      exact congrArg _ (List.map_congr_left fun j _ => Matrix.ext fun _ _ => t2 j _)))
  refine ⟨_, w498036 (w443908 E γ).d.two w456038, ν, (map_mul _ _ _).symm.trans ((congrArg E.O.subtype.mapMatrix w475049).trans ?_)⟩
  rw [map_mul, w956639, w617143]
  exact congrArg _ (Matrix.ext fun _ _ => t1 _)
theorem v761929 (ta : w393002 H E) (le : Λ' ≤ Λ) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * w457498 = 1) (a : w457498 * ϱ.map E.τ ∈ G H Λ' E.O.toSubring) :
    ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ ∃ k ∈ G H Λ' E.O.toSubring, ϱ = g.map E.ι * (H.w857491 ν E.v * k) := by
  have c : ∀ N, ((List.range N).map fun j => (w457498 * ϱ.map E.τ).map (E.τ ^ j : F ≃+* F)).prod = w457498 * ϱ.map (E.τ ^ N : F ≃+* F) :=
    fun N => by
      induction N with
      | zero => exact (mul_eq_one_comm.1 e).symm
      | succ N ih => rw [List.prod_range_succ, ih, Matrix.map_mul, mul_assoc, v745273 (w823280 _ e), pow_succ]; rfl
  obtain ⟨k, w456038, ν, w475049⟩ := ta _ _ a (by rw [c, E.w670872.2.2.2.2.1]; exact mul_eq_one_comm.1 e)
  obtain ⟨η, b⟩ := w271716 γ.d.w739279 (v994369 E) ν
  rw [← sub_add_cancel ν ((ε : ℤ) • η), ← w571527, w679642, zpow_natCast, E.w670872.2.2.2.2.2.1, w880083, mul_one] at w475049
  generalize ν - (ε : ℤ) • η = ν at b w475049
  obtain ⟨w303567, w824431, w353047⟩ := w629621 (w983202 E γ).d.tow161820 w456038
  obtain ⟨g, hg⟩ := w807418 E (M := ϱ * (k⁻¹ * H.w857491 (-ν) E.v)) (by
    rw [Matrix.map_mul, Matrix.map_mul, w568511, ← v745273 e (ϱ.map _), ← v745273 w353047 (w457498 * _), w475049]
    simp only [mul_assoc, v745273 (w823280 E.τ w824431), v745273 (w082909 ν E.ζ)])
  exact ⟨g, w541907 (w763547 E γ) E.ι (hg ▸ mul_mem h (mul_mem (w359530 le (w515524 le_top w303567)) (v011509.w202949 (w821735 _ _)))), ν, b, k, w456038, by
    simp only [hg, mul_assoc, v745273 (w573136 ν E.v), w353047, mul_one]⟩
theorem w535486 (L : ∀ v ∈ Λ', (ε : ℤ) ∣ v ⬝ᵥ ν) (h : g ∈ G H Λ' ⊤) : ∃ j ∈ G H Λ' (⊤ : Subring K), w731930 H ν E j = g.map E.ι := by
  obtain ⟨j, hj⟩ := w807418 E (M := H.w857491 ν E.v * g.map E.ι * H.w857491 (-ν) E.v) (Matrix.ext fun a b => by
    rw [map_apply, w026891, dotProduct_neg, ← sub_eq_add_neg, ← sub_dotProduct, map_apply]
    refine (E.w670872.2.2.2.2.2.2.1 _).2 ((eq_or_ne (g a b) 0).elim (fun z => ⟨0, by simp [z]⟩) fun z => ?_)
    obtain ⟨r, e⟩ := L _ (by_contra fun f => z (w433694 h a b f))
    exact ⟨_, by rw [e, ← w012720, ← map_mul]⟩)
  exact ⟨j, w541907 (w763547 E γ) E.ι (hj ▸ mul_mem (mul_mem (v011509.w202949 (w821735 _ _)) (w714104 E γ h)) (v011509.w202949 (w821735 _ _))), by
    simp only [w284523, hj, mul_assoc, v745273 (w573136 ν E.v), w573136, mul_one]⟩
theorem w813530 (la : w150140 H E) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (h : w613442 H Λ E.W.toSubring E.ϖ g 0) (c : w731930 H ν E g ∈ w794519 E.O.toSubring) :
    ∃ j ∈ G H Λ (⊤ : Subring K), w731930 H ν E j ∈ G H Λ E.O.toSubring ∧ j⁻¹ * g * j.map E.σ ∈ G H Λ E.W.toSubring := by
  have w513058 := (w763547 E γ).d.tow161820
  obtain ⟨Λ', L⟩ : ∃ Λ' : v574918 l, ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν := ⟨Λ ⊓ (AddSubgroup.zmultiples (ε : ℤ)).comap
    (AddMonoidHom.mk' (· ⬝ᵥ ν) fun a b => add_dotProduct a b ν), fun v => and_congr_right' Int.mem_zmultiples_iff⟩
  have le : Λ' ≤ Λ := fun v a => ((L v).1 a).1
  obtain ⟨k, w456038, w475049⟩ := v477196 E γ hν L h c
  obtain ⟨y, w223984, y2⟩ := la _ k w456038
  obtain ⟨w501625, w822701, w372155⟩ := w629621 w513058 w223984
  obtain ⟨j, w630743, w367541⟩ := w535486 E γ (ν := ν) (fun v a => ((L v).1 a).2) (w515524 le_top w501625)
  replace w630743 := w359530 le w630743
  obtain ⟨w030712, w437510, w908106⟩ := w629621 w513058 w630743
  refine ⟨j, w630743, w367541 ▸ w907598 E γ (w359530 le w501625), v678372 E γ hν (mul_mem (mul_mem w030712 h.v509008)
    (w147120 (E.σ : K →+* K) w513058.two (fun _ _ => trivial) w630743)) ?_⟩
  have := w475049.w391106 ((w353037 E).2 (w271482 γ w223984)) ((w353037 E).2 (w271482 γ (w147120 (E.σ : K →+* K) w513058.two (w785121 E) w501625)))
  rw [← Matrix.map_mul, ← Matrix.map_mul, y2, RingHom.coe_coe, w823280 E.σ w822701, Matrix.map_one _ E.ι.map_zero E.ι.map_one] at this
  rwa [map_mul, map_mul, w035341, w367541, ← w779472, left_inv_eq_right_inv (show w731930 H ν E j⁻¹ * y⁻¹.map E.ι = 1 by
    rw [← w367541, ← map_mul, w908106, map_one]) (w823280 E.ι w372155)]
theorem w665999 (ta : w393002 H E) (la : w150140 H E) (hp : 2 * ε < p) (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1)
    (hb : w293723.w875043 H Λ E.W.toSubring E.ϖ μ b) (bs : b.map E.σ = b) (h : ϱ ∈ G H Λ ⊤) (e : ϱ * w457498 = 1)
    (d : w457498 * b.map E.ι * ϱ ∈ T H ⊤) (a : w457498 * ϱ.map E.s ∈ N H Λ E.O.toSubring) (a' : w457498 * ϱ.map E.τ ∈ N H Λ E.O.toSubring) :
    ∃ (w : w189449 l) (m : ℕ → Fin l → ℤ), v174850 H w (w457498 * ϱ.map E.τ) ∧ (∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) ∧ m ε = m 0 ∧
      (∀ i a, |H.wt a ⬝ᵥ m i| ≤ 1) ∧ (∃ s ∈ G H Λ E.W.toSubring, ∃ w, v174850 H w s ∧ ∀ v, w v ⬝ᵥ m 0 = v ⬝ᵥ μ) ∧
      ∃ g ∈ G H Λ (⊤ : Subring K), ∃ ν, (∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) ∧ (∃ k ∈ G H (w095070 Λ (∑ i ∈ Finset.range ε, m i)) E.O.toSubring,
        ϱ = g.map E.ι * (H.w857491 ν E.v * k)) ∧ ∃ y : w427199 n K, g⁻¹ * (y * g).map E.σ ∈ G H Λ E.W.toSubring ∧
        w457498 * y.map E.ι * ϱ ∈ T H E.O.toSubring ∧ w457498 * y.map E.ι * ϱ * w150603 H (v594492 E m) = w457498 * b.map E.ι * ϱ := by
  have σ := γ.d.w739279
  have w513058 := (w763547 E γ).d.tow161820
  have w561207 := (w983202 E γ).d.tow161820
  have w747542 := w443908 E γ
  have φ := w145921 E.w630540.2.1
  have ψ := w145921 E.w630540.1
  obtain ⟨w, hw⟩ := w741935 w747542 a'
  obtain ⟨w', hw'⟩ := w741935 w747542 a
  have o : v676901 w ^ ε = 1 := w888514 σ fun i => by_contra fun f => one_ne_zero ((one_apply_eq i).symm.trans
    ((w536605 (show 1 = w457498 * ϱ.map (E.τ ^ ε : F ≃+* F) by rw [E.w670872.2.2.2.2.1]; exact (mul_eq_one_comm.1 e).symm) i i).trans
      (w606573 E.τ e hw ε i i (Ne.symm f))))
  obtain ⟨χ, x1, w838305⟩ := w344779 (H := H) E.w630540.2.2.2.2.2 o
  have lv : ∀ {M : w427199 n F} {w η}, M ∈ N H Λ E.O.toSubring → v174850 H w M → (∀ v, w v ⬝ᵥ η = v ⬝ᵥ η) → M ∈ G H (w095070 Λ η) E.O.toSubring :=
    fun a b c => w292380 w747542.x w747542.d a.1 fun i j f => b i j fun z => f (by rw [z, c])
  obtain ⟨g, w586492, ν, hν, k, w456038, r⟩ := v761929 E γ ta (Λ' := w095070 Λ χ) inf_le_left h e (lv a' hw x1)
  obtain ⟨g1, g2, w731638⟩ := w629621 w513058 w586492
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = H.w857491 ν E.v * k := ⟨_, rfl⟩
  have w507880 : θ ∈ G H (w095070 Λ χ) ⊤ := hθ ▸ mul_mem (v011509.w202949 (w821735 _ _)) (w515524 le_top w456038)
  obtain ⟨w742904, w321930, w823182⟩ := w629621 w561207 w507880
  rw [← hθ] at r
  obtain rfl : w457498 = θ⁻¹ * g⁻¹.map E.ι := left_inv_eq_right_inv (mul_eq_one_comm.1 e) (r ▸ w962140 (w823280 E.ι g2) w321930)
  have w085608 : ∀ y : w427199 n K, θ⁻¹ * g⁻¹.map E.ι * y.map E.ι * ϱ = θ⁻¹ * (g⁻¹ * y * g).map E.ι * θ := fun y => by
    simp only [r, Matrix.map_mul, mul_assoc]
  obtain ⟨μ', t1, t2, w823203⟩ := v665522 γ ψ c hb w586492 (η := χ) (w541907 (w763547 E γ) E.ι (by
    have := mul_mem (mul_mem w507880 (v011509.w202949 d)) w742904
    rwa [w085608, mul_assoc θ⁻¹, v745273 w321930, mul_assoc _ θ, w321930, mul_one] at this))
  choose D hD using v757872 w
  have m1 : ∀ i v, w v ⬝ᵥ D^[i + 1] μ' = v ⬝ᵥ D^[i] μ' := fun i v => by rw [Function.iterate_succ_apply', hD]
  have w066881 : D^[ε] μ' = D^[0] μ' := by
    have : ∀ i v, (v676901 w ^ i) v ⬝ᵥ D^[i] μ' = v ⬝ᵥ μ' := fun i v => by
      induction i with
      | zero => rfl
      | succ i ih => rw [pow_succ', ← ih]; exact m1 i _
    exact dotProduct_eq _ _ fun v => by rw [dotProduct_comm, dotProduct_comm _ v]; exact (o ▸ this ε v :)
  have w894543 : ∀ i a, |H.wt a ⬝ᵥ D^[i] μ'| ≤ 1 := fun i => by
    induction i with
    | zero => exact t2
    | succ i ih =>
      intro j
      obtain ⟨j', f, -⟩ := (hw.v308409 (w629621 w561207 a'.1).2.1).ex w561207 (w629621 w561207 a'.1).1 j
      rw [← w.apply_symm_apply (H.wt j), m1, ← f]
      exact ih j'
  refine ⟨w, fun i => D^[i] μ', hw, m1, w066881, w894543, w823203, ?_⟩
  change w613442 _ _ _ _ _ ((fun i => D^[i] μ') 0) at t1
  change ∀ i v, _ ⬝ᵥ (fun i => D^[i] μ') (i + 1) = _ ⬝ᵥ (fun i => D^[i] μ') i at m1
  change (fun i => D^[i] μ') ε = (fun i => D^[i] μ') 0 at w066881
  change ∀ i a, |_ ⬝ᵥ (fun i => D^[i] μ') i| ≤ 1 at w894543
  generalize (fun i => D^[i] μ') = m at *
  have w258653 : ∀ v, w v ⬝ᵥ ∑ i ∈ Finset.range ε, m i = v ⬝ᵥ ∑ i ∈ Finset.range ε, m i := fun v => by
    conv_lhs => rw [← w441310 m w066881]
    simp only [dotProduct_sum, m1]
  obtain ⟨t, s1, s2, k₀, w624511, w886459, -⟩ := o097893 E w321930 (w := w) (by
    rwa [r, Matrix.map_mul, w873598, mul_assoc, v745273 (w823280 E.ι w731638)] at hw) γ hν w456038 hθ m1 w066881 w894543 (fun i f => w838305 _ w258653 i f.2) hp
  obtain ⟨w407511, w215507, w550863⟩ := w629621 w513058 s1
  have w748634 : w613442 H (w095070 Λ χ) E.W.toSubring E.ϖ (g⁻¹ * b * g * t⁻¹) 0 := add_neg_cancel (m 0) ▸ t1.mul (w613442.v308409 w513058 (by
    have := ((w613442.G w886459).w061407 (.w857491 (ϖ := E.ϖ) (m 0))).w351944 (.G (w629621 w513058 w624511).1)
    rwa [mul_assoc _ (H.w857491 (-m 0) _), w573136, mul_one, mul_assoc, (w629621 w513058 w624511).2.1, mul_one] at this) w215507)
  have f1 : θ⁻¹ * (g⁻¹ * b * g * t⁻¹).map E.ι * θ * w150603 H (v594492 E m) = θ⁻¹ * g⁻¹.map E.ι * b.map E.ι * ϱ := by
    rw [w085608, mul_assoc _ θ, ← mul_one (θ * _), ← w823182, ← mul_assoc (θ * _), ← s2, ← mul_assoc, mul_assoc θ⁻¹, ← Matrix.map_mul,
      mul_assoc _ t⁻¹, w550863, mul_one]
  generalize g⁻¹ * b * g * t⁻¹ = y at w748634 f1
  obtain ⟨η, u, u1, w780697⟩ := w347221 φ d
  have w674330 := v066965 w747542 φ (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (w207709 E) (w951289 E) e (w873598 E b) a'.1 hw u1 w780697
  have w399631 := v066965 w747542 φ (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (v184954 E) e ((w779472 E b).symm.trans (by rw [bs])) a.1 hw' u1 w780697
  obtain ⟨u', w991243, u4⟩ : ∃ u' ∈ T H E.O.toSubring, θ⁻¹ * y.map E.ι * θ = u' * H.w857491 (η - ∑ i ∈ Finset.range ε, m i) E.v := by
    refine ⟨_, mul_mem u1 (w468405.2 ⟨fun s => (∏ i ∈ Finset.range ε, (-E.ζ ^ i) ^ m i s)⁻¹, fun s => inv_mem (prod_mem fun i _ =>
      zpow_mem (show -E.ζ ^ i ∈ E.O.toSubring.toSubmonoid.units from ⟨E.O.toSubring.neg_mem (pow_mem (w207709 E) i).1,
        E.O.toSubring.neg_mem (pow_mem (w207709 E) i).2⟩) _), rfl⟩),
      (IsUnit.of_mul_eq_one _ (w798973 (H := H) (v594492 E m))).mul_right_cancel ?_⟩
    rw [f1, w780697, w495937, w495937, mul_assoc, mul_assoc, w119666, w119666]
    refine congrArg (u * w150603 H ·) (funext fun s => ?_)
    simp only [Pi.mul_apply, v594492, w476996, ← neg_mul, mul_zpow, Finset.prod_mul_distrib, Pi.sub_apply, Finset.sum_apply]
    rw [mul_left_comm (E.v ^ _), inv_mul_cancel_left, show ∏ i ∈ Finset.range ε, E.v ^ m i s = E.v ^ ∑ i ∈ Finset.range ε, m i s by
      induction Finset.range ε using Finset.cons_induction <;> simp [*, _root_.zpow_add], ← _root_.zpow_add, sub_add_cancel]
  obtain rfl : η = ∑ i ∈ Finset.range ε, m i := sub_eq_zero.1 (w048398 (Λ := w095070 Λ χ) σ (sub_zero (η - _) ▸ w837185 φ w747542
    ((w613442.G (v011509.w202949 w991243)).w061407 (.w857491 _)) (u4 ▸ w613442.w391106 φ w561207 w507880 w321930 (w748634.map E.ι w513058.two fun a => (E.int a).2).v665726))
      fun i f => w838305 _ (fun v => by rw [dotProduct_sub, dotProduct_sub]; exact congrArg₂ _ (w674330 v) (w258653 v)) i f.2)
  rw [sub_self, w451870, mul_one] at u4
  have le : ∀ i, H.wt i ∈ w095070 Λ χ → H.wt i ∈ w095070 Λ (∑ i ∈ Finset.range ε, m i) := fun i f => w844146.2 ⟨f.1, w838305 _ w258653 i f.2⟩
  have n1 := lv a hw' w399631
  have f2 : (g⁻¹ * g.map E.σ).map E.ι = θ * (θ⁻¹ * g⁻¹.map E.ι * ϱ.map E.s) * θ⁻¹.map E.s := by
    simp only [r, Matrix.map_mul, w779472, mul_assoc, v745273 w321930, w823280 E.s w321930, mul_one]
  obtain ⟨w475049, w303567, w824431⟩ := w629621 w561207 w456038
  obtain ⟨j, w630743, w367541, w030712⟩ := w813530 E γ la hν ((w620617 γ ψ (E.σ : K →+* K) (w785121 E) (w440286 E) w586492 (w541907 (w763547 E γ) E.ι (f2.symm ▸
    mul_mem (mul_mem (w393722 w507880 le) (w515524 le_top n1)) (w147120 (E.s : F →+* F) w561207.two (fun _ _ => trivial) (w393722 w742904 le))))).w061407
      ((w748634.mono le).map (E.σ : K →+* K) w513058.two (w785121 E)).v665726) (by
    convert w271482 w747542 (mul_mem (mul_mem (w393722 w456038 le) n1) (w147120 (E.s : F →+* F) w561207.two (fun a => (E.iso a).1.2)
      (mul_mem (v011509.w202949 w991243) (w393722 w475049 le)))) using 1
    rw [RingHom.coe_coe, RingHom.coe_coe, w284523, Matrix.map_mul, f2, w779472, ← u4, mul_assoc _ θ k⁻¹,
      show θ * k⁻¹ = H.w857491 ν E.v by rw [hθ, mul_assoc, w303567, mul_one], show k = H.w857491 (-ν) E.v * θ by rw [hθ, v745273 (w573136 _ _)]]
    simp only [Matrix.map_mul, w337659, mul_assoc])
  obtain ⟨w437510, w908106, w851291⟩ := w629621 w561207 w367541
  have w207706 : g⁻¹ * (g * y * g⁻¹) * g = y := by rw [mul_assoc g, v745273 w731638, mul_assoc, w731638, mul_one]
  refine ⟨_, mul_mem w586492 (w359530 inf_le_left w630743), ν, hν, ⟨_, mul_mem w437510 (w393722 w456038 le), ?_⟩, g * y * g⁻¹, ?_,
    by rw [w085608, w207706, u4]; exact w991243, by rw [w085608, w207706, f1]⟩
  · rw [r, hθ, Matrix.map_mul, mul_assoc, ← mul_assoc (j.map _), ← v745273 (w082909 ν E.v) (j.map E.ι * _), ← mul_assoc (H.w857491 (-ν) _),
      ← w284523, mul_assoc, v745273 w908106]
  · convert w359530 inf_le_left w030712 using 1
    simp only [Matrix.mul_inv_rev, mul_assoc, v745273 w731638, Matrix.map_mul, RingHom.coe_coe]
end w581521.w476069.w413174
