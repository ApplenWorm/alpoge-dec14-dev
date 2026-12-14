module
public import P.M39853
public import P.M37430
public import P.M71394

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {r n : ℕ}

structure w959400 (S : w911996 D) (n : ℕ) (σ : w228079 r) (Z : w131897 → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → w228079 r) (δ : ℝ) where
  η : w250134 p W.M
  w361703 : η.w106031
  w243205 : ∀ s : OnePoint (w702044 p), v050344 Z (η.v892529 s)
  w390840 : ∀ v : v617641, dist (η.v892529 (v343061 (K := w702044 p) p (v.v500975 p))) (w497057 S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, w406324 u → 0 ≤ w530770 (w628217.w220534 _ u) η
  neg : ∀ B : w036615, -w790473 p n σ - δ ≤ w530770 (w628217.w220534 _ (B.v480196 W)) η
  w350803 : η.v201174 ≤ w852782 p n σ + δ
  gen : ∀ j, w518834 p (y j) → ∀ v : v617641, w362081 p n (y j) σ - δ ≤ w530770 (w628217.w220534 _ (w497057 S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ v383305 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : v617641, (v = none → w518834 p (y j)) →
      w183652 p n (y j) σ - δ ≤ w628217.v748064 (v343061 (K := w702044 p) p (v.v500975 p)) (w497057 S n (y j) Z v) η

variable (S : w911996 D) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} {σ : w228079 r}

def w959400.w134502 {J : Type} {y : J → w228079 r} {δ : ℝ} (c : w311222 S n σ Z y δ) :
    w959400 S n σ Z y δ :=
  ⟨c.η, c.w361703, c.w243205, c.w390840, c.pos, c.neg, c.w350803, c.gen, c.con⟩

theorem w914063 (hW : w883580.w356041) (hn : 1 ≤ n) (w512847 : w369767 Z) (hσ : w192414 n σ)
    (w097013 : w948984 p σ) {J : Type} [Fintype J] (y : J → w228079 r) (hy : ∀ j, w192414 n (y j)) {δ : ℝ}
    (hδ : 0 < δ) : Nonempty (w959400 S n σ Z y δ) := by
  exact (w925054.w136895 S hW hn w512847 hσ w097013 y hy hδ).map (w959400.w134502 S)

theorem w843151 (hW : w883580.w356041) (hn : 1 ≤ n) (w512847 : w369767 Z) (hσ : w192414 n σ)
    (w097013 : w948984 p σ) (N : Finset (OnePoint (ZMod p))) (y y₀ : OnePoint (ZMod p) → w228079 r)
    (hy : ∀ v, w192414 n (y v)) (hy₀ : ∀ v, w192414 n (y₀ v)) (w516450 : ∀ v, w518834 p (y₀ v))
    (w328243 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ v383305 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal)
    (ℓ w046085 : OnePoint (ZMod p) → v617641) (hℓ : ∀ v, (ℓ v).v500975 p = v) (w730413 : ∀ v, (w046085 v).v500975 p = v)
    (w649686 : ∀ v, ℓ v = none → w518834 p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, w406324 (u v))
    (s : v617641) :
    ∑ v ∈ N, (w183652 p n (y v) σ + w362081 p n (y₀ v) σ) - w852782 p n σ ≤
      w530770 (v812354 p N (fun v => w497057 S n (y v) Z (ℓ v) ⊞₂ w497057 S n (y₀ v) Z (w046085 v) ⊞₂ u v) (s.v500975 p))
        (w497057 S n σ Z s) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => w497057 S n (y v) Z (ℓ v) ⊞₂ w497057 S n (y₀ v) Z (w046085 v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (w183652 p n (y v) σ + w362081 p n (y₀ v) σ) - w852782 p n σ with hL
  set hh : W.M.F := v812354 p N z (s.v500975 p) with w502788
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : 0 < 2 * (N.card : ℝ) + 1 + w225675 hh := by
    have := w603083 hh; have := (Nat.cast_nonneg N.card : (0 : ℝ) ≤ N.card); linarith
  set δ : ℝ := ε / (2 * (N.card : ℝ) + 1 + w225675 hh) with w930953
  have hδ : 0 < δ := div_pos hε hK
  have w750954 : (2 * (N.card : ℝ) + 1 + w225675 hh) * δ = ε := by
    rw [w930953]; field_simp
  let w580876 : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → w228079 r := Sum.elim y y₀
  have w315725 : ∀ j, w192414 n (w580876 j) := by
    rintro (v | v)
    · exact hy v
    · exact hy₀ v
  obtain ⟨c⟩ := w914063 S hW hn w512847 hσ w097013 w580876 w315725 hδ
  have hinj : Function.Injective (v343061 (K := w702044 p) p) := (v343061 (K := w702044 p) p).injective
  set N' : Finset (OnePoint (w702044 p)) := N.map (v343061 (K := w702044 p) p) with hN'
  set z' : OnePoint (w702044 p) → W.M.F := fun w => z (Function.invFun (v343061 (K := w702044 p) p) w) with hz'
  have w808970 : ∀ v, z' (v343061 (K := w702044 p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have w925635 : ∀ v ∈ N, w183652 p n (y v) σ + w362081 p n (y₀ v) σ - 2 * δ ≤
      w628217.v748064 (v343061 (K := w702044 p) p v) (z v) c.η := by
    intro v _
    have h1 := c.con (Sum.inl v) (w328243 v) (ℓ v) (w649686 v)
    have h2 := c.gen (Sum.inr v) (w516450 v) (w046085 v)
    have h3 := c.pos (u v) (hu v)
    rw [hℓ v] at h1
    have h4 := w628217.w935685 (ξ := c.η) (s := v343061 (K := w702044 p) p v) (z := w497057 S n (y v) Z (ℓ v))
      (z' := w497057 S n (y₀ v) Z (w046085 v))
    have h5 := w628217.w935685 (ξ := c.η) (s := v343061 (K := w702044 p) p v)
      (z := w497057 S n (y v) Z (ℓ v) ⊞₂ w497057 S n (y₀ v) Z (w046085 v)) (z' := u v)
    simp only [w580876, Sum.elim_inl, Sum.elim_inr] at h1 h2
    simp only [hz]
    linarith
  have w498103 : L - (2 * (N.card : ℝ) + 1) * δ ≤ w628217.w943908 N' z' c.η := by
    have hsum : ∑ v ∈ N, (w183652 p n (y v) σ + w362081 p n (y₀ v) σ - 2 * δ) ≤
        ∑ v ∈ N, w628217.v748064 (v343061 (K := w702044 p) p v) (z v) c.η := Finset.sum_le_sum w925635
    have w739702 : w628217.w943908 N' z' c.η = ∑ v ∈ N, w628217.v748064 (v343061 (K := w702044 p) p v) (z v) c.η - c.η.v201174 := by
      simp only [w628217.w943908, hN', Finset.sum_map, w808970]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have w375690 := c.w350803
    rw [w739702, hL]
    linarith
  have hle := (w518792 p N' z').le c.η c.w361703
  have w423081 := w628217.w024730 (ξ := c.η) (η := v090231 p N' z') (s := v343061 (K := w702044 p) p (s.v500975 p))
  have hCf : (v090231 p N' z').v892529 (v343061 (K := w702044 p) p (s.v500975 p)) = hh := by
    rw [w865830]; rfl
  rw [hCf] at w423081
  have w752278 := c.w390840 s
  have hlip := w366186 hh (c.η.v892529 (v343061 (K := w702044 p) p (s.v500975 p))) (w497057 S n σ Z s)
  rw [w044525 hh, w044525 hh] at hlip
  have w760735 := (abs_le.1 hlip).2
  have hm : w225675 hh * dist (c.η.v892529 (v343061 (K := w702044 p) p (s.v500975 p))) (w497057 S n σ Z s) ≤ w225675 hh * δ :=
    mul_le_mul_of_nonneg_left w752278 (w603083 _)
  rw [w044525]
  nlinarith [w750954]


theorem w912946 (hW : w883580.w356041) (hn : 1 ≤ n) (w512847 : w369767 Z) (hσ : w192414 n σ)
    (w097013 : w948984 p σ) {g : ℝ} (hg : 1 ≤ g) (w742439 : w118923 p (fun μ => (g * μ).toNNReal) σ)
    {J : Type} [Fintype J] (y : J → w228079 r) (hy : ∀ j, w192414 n (y j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : w959400 S n σ Z y δ, ∀ u : W.M.F,
      (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, w530770 u (w085783 S n σ Z v) -
          w225675 u * (√(2 * g * w852782 p n σ / p) + δ) ≤ w530770 (w628217.w220534 _ u) c.η := by
  classical
  have w453817 : (0 : ℝ) < g := by linarith
  set g' : ℝ≥0 := g.toNNReal with hg'
  have w418684 : (g' : ℝ) = g := Real.coe_toNNReal g w453817.le
  have w568271 : g' ≠ 0 := by
    intro h0; rw [h0] at w418684; simp at w418684; linarith
  set t : ℝ≥0 := g'⁻¹ with ht
  have w111155 : t * g' = 1 := inv_mul_cancel₀ w568271
  have w733085 : (t : ℝ) = g⁻¹ := by rw [ht, NNReal.coe_inv, w418684]
  have w795788 : w192414 n (t • σ) := fun i => by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hσ i
    refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB m μ
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hd m μ
    · funext μ; simp only [Pi.smul_apply, smul_eq_mul, hz m hm', Pi.zero_apply, mul_zero]
  have w949199 : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ v383305 p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal := by
    intro i l μ hμ _
    have h : σ i.castSucc l μ ≤ σ i.succ l μ + (g * μ).toNNReal := w742439 i l μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    have hgm : (g * μ).toNNReal = g' * μ.toNNReal := by
      rw [hg', Real.toNNReal_mul w453817.le]
    rw [hgm] at h
    calc t * σ i.castSucc l μ ≤ t * (σ i.succ l μ + g' * μ.toNNReal) := by gcongr
      _ = t * σ i.succ l μ + μ.toNNReal := by rw [mul_add, ← mul_assoc, w111155, one_mul]
  set G : ℝ := w183652 p n σ σ with hG
  have w875819 : ∀ v : v617641, w225675 (w497057 S n σ Z v) ^ 2 = G := fun v => by
    rw [← w206583, w157749 S hσ hσ w512847 v]
  have w736210 : 0 ≤ G := by rw [← w875819 none]; positivity
  set A : ℝ := √G with hA
  have w671926 : 0 ≤ A := Real.sqrt_nonneg _
  have hnA : ∀ v : v617641, w225675 (w497057 S n σ Z v) = A := fun v => by
    rw [hA, ← w875819 v, Real.sqrt_sq (w603083 _)]
  set C : ℝ := 2 * g / p + 2 * g + 2 * A + 1 with hC
  have w819175 : 0 < C := by
    have : 0 ≤ 2 * g / p := div_nonneg (by linarith) (Nat.cast_nonneg p)
    rw [hC]; linarith
  set δ' : ℝ := min 1 (min δ (δ ^ 2 / C)) with w472162
  have w604623 : 0 < δ' := lt_min one_pos (lt_min hδ (div_pos (pow_pos hδ 2) w819175))
  have w059560 : δ' ≤ 1 := min_le_left _ _
  have w884580 : δ' ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have w104883 : δ' * C ≤ δ ^ 2 := by
    have h : δ' ≤ δ ^ 2 / C := (min_le_right _ _).trans (min_le_right _ _)
    calc δ' * C ≤ δ ^ 2 / C * C := by gcongr
      _ = δ ^ 2 := div_mul_cancel₀ _ w819175.ne'
  let w580876 : Option J → w228079 r := fun o => o.elim (t • σ) y
  have w315725 : ∀ j, w192414 n (w580876 j) := by
    rintro (_ | j)
    · exact w795788
    · exact hy j
  obtain ⟨c⟩ := w925054.w136895 S hW hn w512847 hσ w097013 w580876 w315725 w604623
  exact ⟨w959400.w134502 S (c.v243971 S some (fun _ => rfl) w884580), fun u =>
    w925054.w413137 S w512847 hσ c none rfl w795788 w949199 w453817 w733085 w671926 hnA w604623 w059560 hδ w104883 u⟩

end w920300.w047857
