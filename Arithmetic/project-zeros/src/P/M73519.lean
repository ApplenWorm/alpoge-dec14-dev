module

public import P.M38209
public import P.M96319

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w128345
variable {V : Type} {w914793 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (w914793 v)]
  [∀ v, Fintype (Wo v)]

abbrev w572227 (w914793 Wo : V → Type) (m ν : ℕ) : Type :=
  (∀ s : v810589 V m, Fin ν → w914793 s.1.2 × Wo s.1.2) → ℚ

abbrev w661848 (y : V → v297605) (m : ℕ) (s : v810589 V m) : v297605 := w510113 y s.1

def w589732 (T : (∀ v, w914793 v × Wo v) → ℚ) (m R ν : ℕ) (a : w572227 w914793 Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((w378154 T m R).w857491 ν).v038025 u θ

variable {T : (∀ v, w914793 v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def v208223 (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem w758577 {a : ι → w572227 w914793 Wo m ν} (h : ∀ i, w589732 T m R ν (a i))
    (w : Fin n → ι) :
    w589732 T m R (n * ν) fun x => w115841 a w fun s => v208223 _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', w425588, he⟩ := w889322.w786106 (w378154 T m R) n ν (u ∘ w) (θ ∘ w) fun _ ↦ hθ _
  refine ⟨u', θ', w425588, funext fun x ↦ ?_⟩
  rw [he]
  simp only [w115841, ha]
  rfl

theorem w589732.w148252 {a : w572227 w914793 Wo m ν} (h : w589732 T m R ν a) (h0 : a ≠ 0)
    (n : ℕ) :
    ∃ a' : w572227 w914793 Wo m (n * ν), w589732 T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : v810589 V m → v297605), G.val (w156992 a' p) = n * G.val (w156992 a p) := by
  let a' : w572227 w914793 Wo m (n * ν) := fun x ↦
    w115841 (fun _ : Unit ↦ a) (fun _ : Fin n ↦ ()) fun s ↦ v208223 _ n ν (x s)
  have e : w280625 a' (w857491 n a) := w280625.v230986 (fun s ↦ v208223 _ n ν) fun _ ↦ rfl
  exact ⟨a', w758577 (fun _ ↦ h) _, e.2.v163401.v915263 (w825182 h0 n),
    fun G p ↦ (G.congr e p).trans (G.pow a p n)⟩

theorem w575774 [Nonempty V] (h0 : T ≠ 0) (y : V → v297605) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat}
    (hK : IsCompact K) (w125360 : ∀ G ∈ K, w449557 G T y c) (hs : ∀ G ∈ K, s < G.val (w156992 T y))
    (m : ℕ) :
    ∃ (r w366876 : ℕ), 0 < w366876 ∧ ∀ ν, w366876 ∣ ν → ∃ a : Fin r → w572227 w914793 Wo m ν,
      (∀ i, w589732 T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (w156992 (a i) (w661848 y m)) := by
  classical
  have hM := pow_pos (Nat.cast_add_one_pos (α := ℝ) m) (Fintype.card V)
  have low : ∀ G ∈ K, ∃ ν > 0, ∃ b, (w589732 T m R ν b ∧ b ≠ 0) ∧
      ν * (m + 1) ^ Fintype.card V * s < G.val (w156992 b (w661848 y m)) := fun G hG ↦ by
    have hε := half_pos (mul_pos hM (sub_pos.2 (hs G hG)))
    obtain ⟨ν, hν, u, θ, hθ, w713276, w800715⟩ := w362293 G h0 y (w125360 G hG) hR hc m hε
    exact ⟨ν, hν, _, ⟨⟨u, θ, hθ, rfl⟩, w713276⟩, by nlinarith [mul_pos (Nat.cast_pos.2 hν) hε]⟩
  choose! nu w247376 b hb hlt using low
  let U : K → Set Flat := fun G ↦
    {G' | nu G.1 * (m + 1) ^ Fintype.card V * s < G'.val (w156992 (b G.1) (w661848 y m))}
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U
    (fun _ ↦ isOpen_lt continuous_const (Flat.v959279 _))
    fun G hG ↦ Set.mem_iUnion.2 ⟨⟨G, hG⟩, hlt G hG⟩
  have key : ∀ (i : K) (ν : ℕ), nu i.1 ∣ ν → ∃ c, (w589732 T m R ν c ∧ c ≠ 0) ∧
      ∀ G ∈ U i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (w156992 c (w661848 y m)) := by
    rintro ⟨G, hG⟩ ν ⟨k, rfl⟩
    rw [mul_comm]
    obtain ⟨a', ha', hne', w107972⟩ := (hb G hG).1.w148252 (hb G hG).2 k
    refine ⟨a', ⟨ha', hne'⟩, fun G' hG' ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left (le_of_lt hG') (Nat.cast_nonneg (α := ℝ) k)
    rw [w107972]; push_cast; linarith
  refine ⟨t.card, ∏ i ∈ t, nu i.1, prod_pos fun i _ ↦ w247376 i.1 i.2, fun ν hν ↦ ?_⟩
  choose c hc using fun i : t ↦ key i.1 ν ((dvd_prod_of_mem _ i.2).trans hν)
  refine ⟨c ∘ t.equivFin.symm, fun _ ↦ (hc _).1, fun G hG ↦ ?_⟩
  obtain ⟨i, hi, w498175⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using (hc ⟨i, hi⟩).2 G w498175⟩

theorem w895318 {a : ι → w572227 w914793 Wo m ν} (ha : ∀ i, w589732 T m R ν (a i))
    {ord : V → ℕ} {h : ℝ} (hT : w417749 T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(w115841 a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  choose u θ hθ e using ha
  simp only [w115841, Rat.cast_prod, abs_prod]
  calc _ ≤ ∏ _k : Fin n, Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) :=
        prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
          rw [e]; exact w569031 hT hR (hθ _) _
    _ = _ := by rw [Fin.prod_const, ← Real.exp_nat_mul]; ring_nf

theorem w813225 (F : Flat) (y : V → v297605) (hT : Integral T) (h0 : T ≠ 0)
    {Y : (∀ v, w914793 v × Wo v) → ℚ} (hY : Integral Y) {N : ℕ}
    (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (w156992 Y y) ≤ F.val (w156992 T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ),
      Flat.w844658 (w661848 y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → w572227 w914793 Wo m ν), (∀ i, w589732 T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, w623087 F (w661848 y m) (w115841 a w) B
        (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊) (H * ν * n)
        (ν * (m + 1) ^ Fintype.card V *
          (F.val (w156992 T y) + Flat.w844658 y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := w674342 F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w ↦ ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := w758577 ha w
  obtain ⟨b, w577920, w224255, w532205, w632953⟩ := hH (n * ν) u θ hθ
  refine ⟨fun z ↦ b fun s ↦ (v208223 _ n ν).symm (z s), fun z ↦ w577920 _,
    fun z ↦ (w224255 _).trans_eq (by push_cast; ring_nf), fun z ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨k, hk⟩ := w532205 fun s ↦ (v208223 _ n ν).symm (z s)
    exact ⟨k, by rw [← hk, ← congrFun he]; simp⟩
  have hres : v949032 _ b := v949032.sub' (fun s ↦ (v208223 _ n ν).symm) fun _ ↦ rfl
  have := w632953 (hres.v915263 hB)
  have := mul_le_mul_of_nonneg_left hε (pow_nonneg (Nat.cast_add_one_pos (α := ℝ) m).le
    (Fintype.card V))
  refine (F.v163401 hres _).trans ?_
  push_cast at *
  nlinarith

end w357961.v174784.w128345
