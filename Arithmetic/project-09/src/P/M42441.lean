module
public import P.M68380
public import P.M23530
public import P.M13073
public import P.M79985

@[expose] public section

noncomputable section
namespace w439130.w056610
open w351061 NumberField MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w564828
  w142954

private theorem w586498 {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : v992012 g p)
    (hg : g ≤ g') : v992012 g' p :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : w854558 g y x) (hg : g ≤ g') : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, w586498 hb hg, he⟩

private theorem v994837 {K F : Type} [Field K] [Field F] (z : v294081 K F) {y : K} (h : y ∈ z.A) :
    z.val y = z.φ ⟨y, h⟩ := by
  simp [v294081.val, h]

private theorem w921950 {K F : Type} [Field K] [Field F] (z : v294081 K F) {σ : Type} (ξ : σ → K)
    (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let w714578 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval w714578 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval w714578 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval w714578 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ w714578) = fun i => z.val (ξ i) := funext fun i => (v994837 z (hξ i)).symm
  rw [v994837 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

private theorem w676426 {P : Pair} {t : ℕ} {u : Fin t → P.K}
    {I : Fin P.n → Fin t} (h : P.w965591 (u ∘ I) ≠ 0) (l : Fin P.n) : u (I l) ≠ 0 := by
  intro h0
  apply h
  unfold Pair.w965591
  refine Matrix.det_eq_zero_of_row_eq_zero l fun j => ?_
  simp [h0]

private theorem w920877 {ι : Type} [Finite ι] [Nonempty ι] (v : ι → ℝ) (b : ι)
    (hb : ∀ b', v b' ≤ v b) : ⨆ b', v b' = v b :=
  le_antisymm (ciSup_le hb) (le_ciSup (Finite.bddAbove_range v) b)

theorem w451230 : w142954 := by
  classical
  intro G G' hL hS hC w778637 g P T m k N f hf hD w768197 w617340
  obtain ⟨t, ht, u, hu, hF⟩ := w617340
  have hG := hL.1
  have hP := w768197.1
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  have w240261 : v686540 P T (G^[8] g) m k u f := w956610 hG hS hD w768197 ht hu
  obtain ⟨j₀, w095346⟩ := P.proper
  have hn : P.n ≤ g := by
    have h1 := Fintype.card_le_of_injective T fun a b h => hind.injective (congrArg P.x h)
    simp only [Fintype.card_fin] at h1
    have h2 := hP.1
    have h3 := j₀.pos
    omega
  let e := (Fintype.equivFin {I : Fin P.n → Fin t // P.w965591 (u ∘ I) ≠ 0}).symm
  have hcard : Fintype.card {I : Fin P.n → Fin t // P.w965591 (u ∘ I) ≠ 0} ≤ t ^ P.n := by
    refine (Fintype.card_subtype_le _).trans ?_
    simp
  obtain ⟨hnR, w633919, w048693, w567135, -⟩ := w434158 hL hn ht hcard
  have hτ : Fintype.card (w198646 P T hind).τ ≤ G (G^[8] g) := by
    change Fintype.card (Fin P.n) ≤ _
    have := w240261.card
    rw [Fintype.card_fin]
    omega
  obtain ⟨hfin, w622310⟩ := hC (w198646 P T hind) (G (G^[8] g)) hτ
  change {c : P.K | w854558 (G (G^[8] g)) (P.x ∘ T) c}.Finite at hfin
  change {c : P.K | w854558 (G (G^[8] g)) (P.x ∘ T) c}.ncard ≤ G (G (G^[8] g)) at w622310
  refine ⟨_, (G (G^[8] g)).factorial, fun a => u ∘ (e a).1, hfin.toFinset, hnR, ⟨?_, ?_⟩,
    fun i => hfin.mem_toFinset.2 (w968506 (w240261.sec i).1 w567135), Nat.factorial_pos _,
    fun a i => hu _, fun a => (e a).2, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ hfin]
    exact w622310.trans w633919
  · intro c hc
    exact w968506 (hfin.mem_toFinset.1 hc) w048693
  intro F _ _ z h𝒢
  have hz : w845992 (G (G^[8] g)) (P.x ∘ T) z := fun c hc => h𝒢 c (hfin.mem_toFinset.2 hc)
  have hxA : ∀ b, P.x b ∈ z.A := fun b => w544671 z hG hz (w240261.coord b).1
  obtain ⟨i₀, hi₀⟩ : ∃ i, f i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hf
    exact ⟨i, hi⟩
  have w961853 := (w121472 z hG hz (w240261.sec i₀).1 (w240261.sec i₀).2 hi₀).2
  have hS : (G (G^[8] g)) ≤ (G (G^[8] g)).factorial := Nat.self_le_factorial _
  have hinf : ∀ w : InfinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.w965591 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, w (z.val (f i)) ≤ ((G (G^[8] g)).factorial : ℝ) *
        (w (z.val (P.x b)) ^ k * w (z.val (P.w965591 (u ∘ I))) ^ m) := by
    intro w
    obtain ⟨b, I, hI, hb, w700477⟩ := w144559 hG w778637 hind hF w240261 z hz w.1
    refine ⟨b, I, hI, hb, fun i => ?_⟩
    obtain ⟨N', w681756, -, hN'⟩ := w700477 i
    exact w971803 w hS w681756
      (mul_nonneg (pow_nonneg (w.1.nonneg _) _) (pow_nonneg (w.1.nonneg _) _)) hN'
  have hfp : ∀ w : FinitePlace F, ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t),
      P.w965591 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      (∀ i, w (((G (G^[8] g)).factorial : ℕ) : F) * w (z.val (f i)) ≤
        w (z.val (P.x b)) ^ k * w (z.val (P.w965591 (u ∘ I))) ^ m) ∧
      (w (((G (G^[8] g)).factorial : ℕ) : F) = 1 → ¬ w874488.w621167 P (fun b => z.val (P.x b)) w →
        ∀ l, w (z.val (u (I l))) = 1) := by
    intro w
    by_cases h :
      w (((G (G^[8] g)).factorial : ℕ) : F) = 1 ∧ ¬ w874488.w621167 P (fun b => z.val (P.x b)) w
    · obtain ⟨b, I, hI, hb, hU, w700477⟩ := w955615 hG w778637 hind hF w240261 z hz w
        (fun N' h0 h1 => w595473 w h.1 h0 h1) h.2
      exact ⟨b, I, hI, hb, fun i => by rw [h.1, one_mul]; exact w700477 i, fun _ _ => hU⟩
    · obtain ⟨b, I, hI, hb, w700477⟩ := w144559 hG w778637 hind hF w240261 z hz w.1
      refine ⟨b, I, hI, hb, fun i => ?_, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
      obtain ⟨N', w681756, w445833, hN'⟩ := w700477 i
      exact w954499 w w681756 w445833 (w.1.nonneg _) hN'
  choose w452174 II hJI w577920 hI using hinf
  choose w528889 w862040 w725057 hbF w172889 w732912 using hfp
  refine ⟨fun h => w961853 (by simpa using congrFun h i₀),
    fun a => (w121472 z hG hz (w240261.jac (e a).1 (e a).1).1 (w240261.jac (e a).1 (e a).1).2.1
      (e a).2).2,
    fun a i => (w121472 z hG hz (w240261.unit _).1 (w240261.unit _).2
      (w676426 (e a).2 i)).2, ⟨j₀, ?_⟩,
    fun _ w => e.symm ⟨II w, hJI w⟩, fun _ w => e.symm ⟨w862040 w, w725057 w⟩, ⟨?_, ?_, ?_⟩⟩
  · have w365541 := w240261.form j₀ 0
    have h0 : aeval (fun i => P.x i / P.x 0) (P.g j₀) = aeval P.x (P.g j₀) := by simp [P.x_zero]
    rw [h0] at w365541
    rw [← w921950 z P.x hxA (P.g j₀)]
    exact (w121472 z hG hz w365541.1 w365541.2 w095346).2
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (w452174 w))) := w920877 _ _ (w577920 w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup, mul_assoc]
    exact hI w i
  · intro w i
    have hsup : (⨆ b, w (z.val (P.x b))) = w (z.val (P.x (w528889 w))) := w920877 _ _ (hbF w)
    simp only [Equiv.apply_symm_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hsup]
    exact w172889 w i
  · intro w hR hM l i
    simp only [Equiv.apply_symm_apply, Function.comp_apply]
    exact w732912 w hR hM i

end w439130.w056610
