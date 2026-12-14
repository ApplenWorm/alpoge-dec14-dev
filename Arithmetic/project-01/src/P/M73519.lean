module

public import P.M38209
public import P.M96319

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784.w128345
variable {V : Type} {w914793 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (w914793 v)] [∀ v, Fintype (Wo v)]

abbrev w572227 (w914793 Wo : V → Type) (m ν : ℕ) : Type := (∀ s : v810589 V m, Fin ν → w914793 s.1.2 × Wo s.1.2) → ℚ

abbrev w661848 (y : V → v297605) (m : ℕ) (s : v810589 V m) : v297605 := w510113 y s.1

def w589732 (T : (∀ v, w914793 v × Wo v) → ℚ) (m R ν : ℕ) (a : w572227 w914793 Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((w378154 T m R).w857491 ν).v038025 u θ

variable {T : (∀ v, w914793 v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def v208223 (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem w758577 {a : ι → w572227 w914793 Wo m ν} (h : ∀ i, w589732 T m R ν (a i)) (w : Fin n → ι) :
    w589732 T m R (n * ν) fun x => w115841 a w fun s => v208223 _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', w425588, h'⟩ := (w378154 T m R).w786106 n ν (fun k => u (w k)) (fun k => θ (w k)) fun k => hθ _
  refine ⟨u', θ', w425588, funext fun x => ?_⟩
  rw [h', w115841]
  exact prod_congr rfl fun k _ => by rw [ha]; rfl

theorem w589732.w148252 {a : w572227 w914793 Wo m ν} (h : w589732 T m R ν a) (h0 : a ≠ 0) (n : ℕ) :
    ∃ a' : w572227 w914793 Wo m (n * ν), w589732 T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : v810589 V m → v297605), G.val (w156992 a' p) = n * G.val (w156992 a p) := by
  have e : w280625 (fun x => w115841 (fun _ : Unit => a) (fun _ : Fin n => ()) fun s => v208223 _ n ν (x s))
      (w857491 n a) := w280625.v230986 (fun _ => v208223 _ n ν) fun _ => rfl
  exact ⟨_, w758577 (fun _ => h) _, e.2.v163401.v915263 (w825182 h0 n),
    fun G p => by rw [G.congr e, G.pow]⟩

theorem w575774 [Nonempty V] (h0 : T ≠ 0) (y : V → v297605) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat} (hK : IsCompact K)
    (w125360 : ∀ G ∈ K, w449557 G T y c) (hs : ∀ G ∈ K, s < G.val (w156992 T y)) (m : ℕ) :
    ∃ (r w366876 : ℕ), 0 < w366876 ∧ ∀ ν, w366876 ∣ ν → ∃ a : Fin r → w572227 w914793 Wo m ν, (∀ i, w589732 T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (w156992 (a i) (w661848 y m)) := by
  have one (G : K) : ∃ ν > 0, ∃ a : w572227 w914793 Wo m ν, w589732 T m R ν a ∧ a ≠ 0 ∧
      ν * (m + 1) ^ Fintype.card V * s < G.1.val (w156992 a (w661848 y m)) := by
    have hε := sub_pos.2 (hs G G.2)
    obtain ⟨ν, hν, u, θ, hθ, ha, w573381⟩ := w362293 G h0 y (w125360 G G.2) hR hc m (half_pos hε)
    refine ⟨ν, hν, _, ⟨u, θ, hθ, rfl⟩, ha, lt_of_lt_of_le ?_ w573381⟩
    have hB : (1 : ℝ) ≤ (m + 1) ^ Fintype.card V := one_le_pow₀ (by simp)
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by exact_mod_cast hν)
  choose ν hν a w005232 ha w573381 using one
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun G : K => {G' : Flat | ν G * (m + 1) ^ Fintype.card V * s < G'.val (w156992 (a G) (w661848 y m))})
    (fun G => isOpen_lt continuous_const (Flat.v959279 _)) fun G hG => Set.mem_iUnion.2 ⟨⟨G, hG⟩, w573381 _⟩
  refine ⟨#t, ∏ G ∈ t, ν G, prod_pos fun G _ => hν G, fun ν' hν' => ?_⟩
  have pow (G : t) : ∃ a' : w572227 w914793 Wo m ν', (w589732 T m R ν' a' ∧ a' ≠ 0) ∧ ∀ G' : Flat,
      ν G * (m + 1) ^ Fintype.card V * s < G'.val (w156992 (a G) (w661848 y m)) →
      ν' * (m + 1) ^ Fintype.card V * s ≤ G'.val (w156992 a' (w661848 y m)) := by
    obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd ((dvd_prod_of_mem ν G.2).trans hν')
    obtain ⟨a', h1, h2, h3⟩ := (w005232 G).w148252 (ha G) n
    refine ⟨a', ⟨h1, h2⟩, fun G' hG' => ?_⟩
    rw [h3, Nat.cast_mul, mul_assoc, mul_assoc, ← mul_assoc (ν G : ℝ)]
    exact mul_le_mul_of_nonneg_left hG'.le n.cast_nonneg
  choose a' h1 h2 using pow
  refine ⟨fun i => a' (t.equivFin.symm i), fun i => h1 _, fun G hG => ?_⟩
  obtain ⟨G₀, hG₀, h⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨G₀, hG₀⟩, by simpa only [Equiv.symm_apply_apply] using h2 ⟨G₀, hG₀⟩ G h⟩

theorem w895318 {a : ι → w572227 w914793 Wo m ν} (ha : ∀ i, w589732 T m R ν (a i)) {ord : V → ℕ} {h : ℝ}
    (hT : w417749 T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(w115841 a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  obtain ⟨u, θ, hθ, he⟩ := w758577 ha w
  have := w569031 (u := u) hT hR hθ fun s => (v208223 _ n ν).symm (z s)
  rw [← he, Nat.cast_mul] at this
  simpa only [Equiv.apply_symm_apply] using this

theorem w813225 (F : Flat) (y : V → v297605) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, w914793 v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (w156992 Y y) ≤ F.val (w156992 T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ), Flat.w844658 (w661848 y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → w572227 w914793 Wo m ν), (∀ i, w589732 T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, w623087 F (w661848 y m) (w115841 a w) B (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊)
        (H * ν * n) (ν * (m + 1) ^ Fintype.card V * (F.val (w156992 T y) + Flat.w844658 y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := w674342 F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w => ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := w758577 ha w
  obtain ⟨A, h1, h2, h3, h4⟩ := hH (n * ν) u θ hθ
  have res : v949032 (fun z => A fun s => (v208223 _ n ν).symm (z s)) A :=
    v949032.sub' (fun _ => (v208223 _ n ν).symm) fun _ => rfl
  refine ⟨fun z => A fun s => (v208223 _ n ν).symm (z s), fun z => h1 _, fun z => ?_, fun z => ?_, fun w713276 => ?_⟩
  · exact (h2 _).trans_eq (by push_cast; ring_nf)
  · simpa only [← he, Equiv.apply_symm_apply] using h3 fun s => (v208223 _ n ν).symm (z s)
  · refine (F.v163401 res _).trans ((h4 (res.v915263 w713276)).trans ?_)
    have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ (m + 1) ^ Fintype.card V)
    push_cast at this ⊢
    linarith

end w357961.v174784.w128345
