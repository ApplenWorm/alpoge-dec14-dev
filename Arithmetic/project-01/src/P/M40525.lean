module
public import P.M24331
public import P.M19796
public import P.M28137
public import P.M58801
public import P.M13097
public import P.M78123

@[expose] public section

noncomputable section

namespace w439130.w611278

open w357961 w357961.w560388.w846893 MvPolynomial w439130 w439130.w611278.w264068

section w358198

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : v897773 ι)

private def w279720 (i : V.dependent) (F : v129527 (w080701.w702044 p) (fun _ : ι => 2)) :
    v129527 (w080701.w702044 p) (fun _ : ι => 2) :=
  w607582 p (w957878 p V i) (w853298 p V.Δ) ((V.v064536 p i).coeff 0) F

private def w951850 (L : List V.dependent) (F : v129527 (w080701.w702044 p) (fun _ : ι => 2)) :
    v129527 (w080701.w702044 p) (fun _ : ι => 2) :=
  L.foldr (w279720 p V) F

private def w565234 : ℕ :=
  ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) + V.Δ.totalDegree +
    (Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (w206245 V li.1 li.2).totalDegree

private theorem w016909 (i : V.dependent) : (V.eqn i).totalDegree ≤ w565234 V := by
  have := Finset.le_sup (f := fun i : V.dependent => (V.eqn i).totalDegree) (Finset.mem_univ i)
  unfold w565234
  omega

private theorem w712956 : V.Δ.totalDegree ≤ w565234 V := by
  unfold w565234
  omega

private theorem w492679 (l i : V.dependent) :
    (w206245 V l i).totalDegree ≤ w565234 V := by
  have := Finset.le_sup (f := fun li : V.dependent × V.dependent =>
    (w206245 V li.1 li.2).totalDegree) (Finset.mem_univ (l, i))
  unfold w565234
  simp only at this
  omega

omit [DecidableEq ι] in
private theorem w291888 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω γ ≤ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω γ' :=
  fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

private theorem w344426 (i : V.dependent) (s : v129527 (w080701.w702044 p) (fun _ : ι => 2)) :
    w957878 p V i (s ^ p) = 0 := by
  rw [Derivation.leibniz_pow]
  simp

private theorem w339273 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) :
    (∀ a x, x ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω a →
      w957878 p V i x ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω
        (a + (w565234 V : ℝ) / p)) ∧
    w853298 p V.Δ ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω ((w565234 V : ℝ) / p) ∧
    (V.v064536 p i).coeff 0 ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω
      ((w565234 V : ℝ) / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun a x hx => w704299 p V hω i
    (fun l => w492679 V l i) hx, ?_, ?_⟩
  · exact w291888 p
      (div_le_div_of_nonneg_right (by exact_mod_cast w712956 V) hp.le)
      (w318620 p hω V.Δ)
  · rw [w900127]
    exact w291888 p
      (div_le_div_of_nonneg_right (by exact_mod_cast w016909 V i) hp.le)
      (w318620 p hω (V.eqn i))

private theorem w405602 (d D : ℝ) (hD : 0 ≤ D) :
    d + ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) ≤ d + 4 * D ∧
      d + ((p - 1 : ℕ) : ℝ) * (D / p + D / p) ≤ d + 4 * D := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((p - 1 : ℕ) : ℝ) / p ≤ 1 := (div_le_one hp).2 (by exact_mod_cast Nat.sub_le p 1)
  have h0 : 0 ≤ ((p - 1 : ℕ) : ℝ) / p := by positivity
  have e1 : ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) = ((p - 1 : ℕ) : ℝ) / p * (4 * D) := by
    ring
  have e2 : ((p - 1 : ℕ) : ℝ) * (D / p + D / p) = ((p - 1 : ℕ) : ℝ) / p * (2 * D) := by ring
  rw [e1, e2]
  constructor <;> nlinarith

private theorem w496320 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent)
    {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω d) :
    w279720 p V i F ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω (d + 4 * w565234 V) := by
  obtain ⟨hE, hδ, hρ⟩ := w339273 p V hω i
  have hD : (0 : ℝ) ≤ (w565234 V : ℝ) / p := by positivity
  exact w291888 p (w405602 p d _ (Nat.cast_nonneg _)).1
    (w900505 (p := p) (E := w957878 p V i) (δ₀ := w853298 p V.Δ)
      (ρ := (V.v064536 p i).coeff 0) (w560912 := fun γ => w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω γ)
      (fun _ _ _ _ hx hy => w294710 hx hy) (fun _ _ h => w291888 p h) hD hD hD hδ hρ hE hF)

private theorem w675192 {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (L : List V.dependent)
    {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω d) :
    w951850 p V L F ∈
      w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω (d + L.length * (4 * w565234 V)) := by
  induction L with
  | nil => simpa [w951850] using hF
  | cons i L ih =>
    refine w291888 p (le_of_eq ?_) (w496320 p V hω i ih)
    simp only [List.length_cons]
    push_cast
    ring

private theorem w083670 (L : List V.dependent) (F G : v129527 (w080701.w702044 p) (fun _ : ι => 2)) :
    w951850 p V L (F + G) = w951850 p V L F + w951850 p V L G := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [w951850, List.foldr_cons] at ih ⊢
    rw [ih]
    exact w963169 _ _ _ _ _ _

private theorem w851699 (L : List V.dependent) {s : v129527 (w080701.w702044 p) (fun _ : ι => 2)}
    (hs : ∀ i, w957878 p V i s = 0) (F : v129527 (w080701.w702044 p) (fun _ : ι => 2)) :
    w951850 p V L (s * F) = s * w951850 p V L F := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [w951850, List.foldr_cons] at ih ⊢
    rw [ih]
    exact w913685 _ _ _ _ (hs i) _

private theorem w005196 (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0)
    (L : List V.dependent) (F : v129527 (w080701.w702044 p) (fun _ : ι => 2)) :
    ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z) (w951850 p V L F) =
      (eval z V.Δ : w080701.w702044 p) ^ (2 * (p - 1) * L.length) *
        ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z) F := by
  induction L with
  | nil => simp [w951850]
  | cons i L ih =>
    simp only [w951850, List.foldr_cons] at ih ⊢
    rw [w279720, w127757 p _ _ _ (Fact.out : p.Prime).pos, ih, w826330]
    · rw [List.length_cons]
      ring
    · rw [w900127, w826330, hz, Int.cast_zero]

private def w174739 (L : List V.dependent) (d : ℝ) (F : v129527 (w080701.w702044 p) (fun _ : ι => 2)) :
    Prop :=
  ∃ A B C : V.dependent → v129527 (w080701.w702044 p) (fun _ : ι => 2),
    (∀ i, A i ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 d ∧
      B i ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 d ∧
        C i ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 d) ∧
    (∀ i ∈ L, A i = 0) ∧
    F = ∑ i, ((V.v064536 p i).coeff 0 * A i +
      ((V.v064536 p i).coeff 1 * B i + (V.v064536 p i).coeff 0 ^ p * C i))

private theorem w548806 (i : V.dependent) : w279720 p V i 0 = 0 := by
  unfold w279720
  simpa using w913685 p (w957878 p V i) (w853298 p V.Δ)
    ((V.v064536 p i).coeff 0) (s := 0) (map_zero _) 0

private theorem w937682 (i : V.dependent) {L : List V.dependent} {d : ℝ}
    {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)} (h : w174739 p V L d F) :
    w174739 p V (i :: L) (d + 4 * w565234 V) (w279720 p V i F) := by
  obtain ⟨A, B, C, w795580, hL, rfl⟩ := h
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  obtain ⟨hE, hδ, hρ⟩ := w339273 p V h1 i
  have hD : (0 : ℝ) ≤ (w565234 V : ℝ) / p := by positivity
  have w015207 := w405602 p d _ (Nat.cast_nonneg (w565234 V))
  have hmul : ∀ a b x y, x ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 a →
      y ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 b →
        x * y ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 (a + b) := fun _ _ _ _ hx hy => w294710 hx hy
  have w499485 : w957878 p V i ((V.v064536 p i).coeff 0) = w853298 p V.Δ := by
    simp [w156786]
  have w439673 : w957878 p V i ((V.v064536 p i).coeff 1) =
      -((V.v064536 p i).coeff 0 ^ (p - 1) * w853298 p V.Δ) := by
    simp [w579127]
  obtain ⟨Y, hY, w107729⟩ := w255233 (p := p) (E := w957878 p V i)
    (δ₀ := w853298 p V.Δ) (ρ := (V.v064536 p i).coeff 0) (ρ₁ := (V.v064536 p i).coeff 1)
    (w560912 := fun γ => w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 γ) w499485 w439673
    hmul (fun _ _ h => w291888 p h) hD hD hD hδ hρ hE (w795580 i).2.1
  obtain ⟨Z, w512847⟩ : ∃ Z : v129527 (w080701.w702044 p) (fun _ : ι => 2), Z = -((((p - 1).factorial :
      w080701.w702044 p)⁻¹) •
    ((-1) ^ p * w593185 (w957878 p V i) (w853298 p V.Δ) (p - 1) (A i))) := ⟨_, rfl⟩
  have w230561 : Z ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 (d + 4 * w565234 V) := by
    have hc := w040578 (E := w957878 p V i) (δ₀ := w853298 p V.Δ)
      (w560912 := fun γ => w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 γ) hmul
      (fun _ _ h => w291888 p h) hδ hE (w795580 i).1 (p - 1)
    have hc' := w291888 p w015207.2 hc
    rw [w512847]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
    rcases neg_one_pow_eq_or (v129527 (w080701.w702044 p) (fun _ : ι => 2)) p with h | h <;> rw [h]
    · rwa [one_mul]
    · rw [neg_one_mul]
      exact Submodule.neg_mem _ hc'
  refine ⟨fun j => if j = i then 0 else w279720 p V i (A j), fun j => w279720 p V i (B j),
    fun j => w279720 p V i (C j) + if j = i then Z + Y else 0, fun j => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Submodule.zero_mem _
    · exact w496320 p V h1 i (w795580 j).1
  · exact w496320 p V h1 i (w795580 j).2.1
  · refine Submodule.add_mem _ (w496320 p V h1 i (w795580 j).2.2) ?_
    split_ifs
    · exact Submodule.add_mem _ w230561 (w291888 p w015207.1 hY)
    · exact Submodule.zero_mem _
  · intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · simp
    · simp only [hL j hj, ite_eq_left_iff]
      intro _
      exact w548806 p V i
  · unfold w279720
    rw [w969916]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [w963169, w963169, w913685 _ _ _ _ (w344426 p V i _)]
    by_cases hji : j = i
    · subst hji
      rw [w639809 p _ _ _ (Fact.out : p.Prime) w499485, w107729]
      simp only [↓reduceIte]
      rw [← w512847]
      ring
    · have h0 : w957878 p V i ((V.v064536 p j).coeff 0) = 0 := by
        simp [w156786, Ne.symm hji]
      have w860464 : w957878 p V i ((V.v064536 p j).coeff 1) = 0 := by
        simp [w579127, Ne.symm hji]
      rw [w913685 _ _ _ _ h0, w913685 _ _ _ _ w860464]
      simp only [hji, ↓reduceIte, add_zero]

private theorem w311694 (L L' : List V.dependent) {d : ℝ}
    {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)} (h : w174739 p V L' d F) :
    w174739 p V (L ++ L') (d + L.length * (4 * w565234 V)) (w951850 p V L F) := by
  induction L with
  | nil => simpa [w951850] using h
  | cons i L ih =>
    have := w937682 p V i ih
    simp only [w951850, List.foldr_cons, List.cons_append, List.length_cons] at this ⊢
    rw [show d + ((L.length + 1 : ℕ) : ℝ) * (4 * (w565234 V : ℝ)) =
      d + L.length * (4 * w565234 V) + 4 * w565234 V by push_cast; ring]
    exact this

end w358198

private theorem w786542 {ι : Type} (p : ℕ) [Fact p.Prime] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι) :
    w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω 1 := by
  classical
  rw [w744804]
  simpa using w558718 p hω u 1

private theorem w330352 {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (V : v897773 ι) {k' : ℕ} (hk : 1 ≤ k') (i : V.dependent) :
    (V.v064536 p i).coeff 1 ∈ w783971 p (w080701.w702044 p) 2 k' (V.v064536 p) ∧
      (V.v064536 p i).coeff 0 ^ p ∈ w783971 p (w080701.w702044 p) 2 k' (V.v064536 p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have w717103 : v957260 p 1 (Finsupp.single (w476218 i) 1) = 1 := by
    simp [v957260, Finsupp.weight_single, w357181]
  have w842001 : v957260 p 1 (Finsupp.single (v545052 i) p) = 1 := by
    simp [v957260, Finsupp.weight_single, w910014, hp0]
  have hk' : (1 : ℝ) ≤ k' := by exact_mod_cast hk
  refine ⟨Submodule.mem_map.2 ⟨X (w476218 i), Submodule.mem_inf.2 ⟨w910113.2 ?_, w606670.2 ?_⟩, ?_⟩,
    Submodule.mem_map.2 ⟨X (v545052 i) ^ p, Submodule.mem_inf.2 ⟨w910113.2 ?_, w606670.2 ?_⟩, ?_⟩⟩
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, w717103]
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, w717103]
    exact hk'
  · change ev (w080701.w702044 p) (fun _ : V.dependent => 2) (V.v064536 p) (X (w476218 i)) = _
    unfold ev
    rw [aeval_X]
    rfl
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, w842001]
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, w842001]
    exact hk'
  · change ev (w080701.w702044 p) (fun _ : V.dependent => 2) (V.v064536 p)
      (X (v545052 i) ^ p) = _
    unfold ev
    rw [map_pow, aeval_X]
    rfl

private theorem w947687 {ι : Type} [DecidableEq ι] (V : v897773 ι)
    (k T k₁ a p : ℕ) [Fact p.Prime] (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (u : ι) (γ : ℝ)
    (P R : v129527 (w080701.w702044 p) (fun _ : ι => 2))
    (B : V.dependent → Fin 2 → v129527 (w080701.w702044 p) (fun _ : ι => 2))
    (w248363 : P ∈ w271546 p _ _ 1 k) (w937202 : R ∈ w271546 p _ _ 1 k) (w261715 : P ∈ w271546 p _ _ τ γ)
    (hB : ∀ i j, B i j ∈ w271546 p _ _ 1 k₁)
    (hrel : V.w647281 p ^ T * (P - w199037 p _ _ (X u) * R) =
      ∑ i, ∑ j, B i j * (V.v064536 p i).coeff j)
    (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0) (w398841 : ¬ (p : ℤ) ∣ eval z V.Δ)
    (hPz : ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z) P ≠ 0) :
    ∃ P' ∈ null p (w080701.w702044 p) 2 (T * w565234 V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * w565234 V) + 1) (V.v064536 p) τ
        (fun _ => a * γ +
          ((T * w565234 V + Fintype.card V.dependent * (4 * w565234 V) : ℕ) : ℝ))
        (fun _ (_ : Unit) => w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ^ a) 1,
      ev (w080701.w702044 p) _ (w664217 p (w080701.w702044 p) z) P' ≠ 0 := by
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨L, w842274⟩ : ∃ L : List V.dependent, L = (Finset.univ : Finset V.dependent).toList :=
    ⟨_, rfl⟩
  have w844754 : (L.length : ℝ) = Fintype.card V.dependent := by
    rw [w842274, Finset.length_toList]
    rfl
  have w484094 : ∀ {ω : ι → ℝ}, (∀ l, 0 ≤ ω l ∧ ω l ≤ 1) →
      V.w647281 p ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω (w565234 V) := by
    intro ω hω
    rw [w382182]
    refine w291888 p ?_ (w539713 (w318620 p hω V.Δ) p)
    have e : (p : ℝ) * ((V.Δ.totalDegree : ℝ) / p) = V.Δ.totalDegree := by field_simp
    rw [e]
    exact_mod_cast w712956 V
  have w225853 : ∀ i, w957878 p V i (w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ^ a) = 0 := by
    intro i
    rw [w744804, ← pow_mul, mul_comm, pow_mul]
    exact w344426 p V i _
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ m ∈ Finset.range a,
      P ^ m * (w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) * R) ^ (a - 1 - m) := ⟨_, rfl⟩
  have w275956 : V.w647281 p ^ T * P ^ a =
      w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ^ a * (V.w647281 p ^ T * R ^ a) +
        S * ∑ i, ∑ j, B i j * (V.v064536 p i).coeff j := by
    have hg := geom_sum₂_mul P (w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) * R) a
    rw [← hS] at hg
    rw [← hrel]
    linear_combination (-(V.w647281 p ^ T)) * hg
  have w650157 : S ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 (a * (k + 1)) := by
    rw [hS]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm' : m < a := Finset.mem_range.1 hm
    have hP1 : P ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 (k + 1) :=
      w291888 p (by linarith) w248363
    have hxR : w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) * R ∈
        w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 (k + 1) :=
      w291888 p (by linarith) (w294710 (w786542 p h1 u) w937202)
    refine w291888 p ?_ (w294710 (w539713 hP1 m) (w539713 hxR (a - 1 - m)))
    have hsum : ((m : ℕ) : ℝ) + ((a - 1 - m : ℕ) : ℝ) ≤ a := by
      exact_mod_cast (by omega : m + (a - 1 - m) ≤ a)
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsum hk]
  have hstart : w174739 p V [] (a * (k + 1) + k₁) (S * ∑ i, ∑ j, B i j * (V.v064536 p i).coeff j) := by
    refine ⟨fun i => S * B i 0, fun i => S * B i 1, fun _ => 0,
      fun i => ⟨w294710 w650157 (hB i 0), w294710 w650157 (hB i 1), Submodule.zero_mem _⟩,
      fun i hi => by simp at hi, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    have e0 : ((0 : Fin 2) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 2) : ℕ) = 1 := rfl
    rw [e0, e1]
    ring
  obtain ⟨A', B', C', w795580, w671926, hfin⟩ := w311694 p V L [] hstart
  have hA : ∀ i, A' i = 0 := fun i => w671926 i (by simp [w842274])
  have w976730 : w951850 p V L (V.w647281 p ^ T * P ^ a) =
      w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ^ a * w951850 p V L (V.w647281 p ^ T * R ^ a) +
        ∑ i, ((V.v064536 p i).coeff 1 * B' i + (V.v064536 p i).coeff 0 ^ p * C' i) := by
    rw [w275956, w083670, w851699 p V L w225853, hfin]
    simp [hA]
  have hk : 1 ≤ T * w565234 V + a * (k + 1) + k₁ +
      Fintype.card V.dependent * (4 * w565234 V) + 1 := by omega
  have hbound : ∀ x : ℝ, x ≤ a * (k + 1) + k₁ + T * w565234 V →
      x + L.length * (4 * w565234 V) ≤ ((T * w565234 V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * w565234 V) + 1 : ℕ) : ℝ) := by
    intro x hx
    rw [w844754]
    push_cast
    linarith
  have hak : (a : ℝ) * k ≤ a * (k + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have w250137 : (0 : ℝ) ≤ T * w565234 V := by positivity
  have hk₁ : (0 : ℝ) ≤ k₁ := by positivity
  have w686147 := w675192 p V h1 L (w294710 (w539713 (w484094 h1) T) (w539713 w248363 a))
  have w396330 := w675192 p V h1 L (w294710 (w539713 (w484094 h1) T) (w539713 w937202 a))
  have hwt := w675192 p V hτ L (w294710 (w539713 (w484094 hτ) T) (w539713 w261715 a))
  refine ⟨w951850 p V L (V.w647281 p ^ T * P ^ a), ?_, ?_⟩
  · refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
      ⟨w291888 p (hbound _ (by linarith)) w686147, w291888 p (le_of_eq ?_) hwt⟩,
      Submodule.mem_iInf _ |>.2 fun _ => ?_⟩)
    · rw [w844754]
      push_cast
      ring
    · rw [w976730]
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (w291888 p (hbound _ (by linarith)) w396330)) (Submodule.sum_mem _ fun i _ => ?_)
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (w330352 p V hk i).1))
        (w291888 p (hbound _ (by linarith)) (w795580 i).2.1))
        (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (w330352 p V hk i).2))
        (w291888 p (hbound _ (by linarith)) (w795580 i).2.2))
  · rw [w005196 p V z hz, map_mul, map_pow, map_pow, w382182, map_pow, w826330]
    have w647932 : (eval z V.Δ : w080701.w702044 p) ≠ 0 := by
      rw [Ne, CharP.intCast_eq_zero_iff (w080701.w702044 p) p]
      exact w398841
    exact mul_ne_zero (pow_ne_zero _ w647932)
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ w647932)) (pow_ne_zero _ hPz))


private theorem w585398 {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

private theorem w890529 {n σ : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℤ)) {d : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ i, (M (π i) i).totalDegree ≤ ∑ _i : n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = Fintype.card n * d := by simp

private def w512239 (N : ℕ) : ℕ := 3 * N + N * N

private def w494862 (N : ℕ) : ℕ := N * w512239 N + N * (4 * w512239 N)

private def w583147 (N a : ℕ) : ℕ := a * (N + 1) + (w494862 N + N + 1)

section Size

variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : v897773 ι)

private theorem w010418 {N : ℕ} (hV : V.w016848 N) :
    Fintype.card V.dependent ≤ N := by
  rw [Fintype.card_coe]
  exact (Finset.card_le_univ _).trans hV.1

private theorem w641013 {N : ℕ} (hV : V.w016848 N) (hΔ : V.Δ ≠ 0)
    (l i : V.dependent) : (w206245 V l i).totalDegree ≤ N + N * N := by
  have hc : V.Δ = (v882934 V).det * w095044 V := Classical.choose_spec V.w245440
  have w557112 : (v882934 V).det ≠ 0 := fun h => hΔ (by rw [hc, h, zero_mul])
  have w473490 : w095044 V ≠ 0 := fun h => hΔ (by rw [hc, h, mul_zero])
  have h1 : (w095044 V).totalDegree ≤ N := by
    have e := totalDegree_mul_of_isDomain w557112 w473490
    rw [← hc] at e
    have := hV.2.2.1
    omega
  have h2 : ((v882934 V).adjugate l i).totalDegree ≤ N * N := by
    rw [Matrix.adjugate_apply]
    refine (w890529 _ (d := N) fun r c => ?_).trans
      (Nat.mul_le_mul_right N (w010418 V hV))
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact (w585398 _ _).trans (hV.2.1 r).1
  exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)

private theorem w635175 {N : ℕ} (hV : V.w016848 N) (hΔ : V.Δ ≠ 0) :
    w565234 V ≤ w512239 N := by
  have h1 : ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) ≤ N :=
    Finset.sup_le fun i _ => (hV.2.1 i).1
  have h3 : ((Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (w206245 V li.1 li.2).totalDegree) ≤ N + N * N :=
    Finset.sup_le fun li _ => w641013 V hV hΔ li.1 li.2
  have h2 := hV.2.2.1
  unfold w565234 w512239
  omega

end Size

private theorem w826001 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : w300491 p κ (v129527 K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → v129527 K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hle : ∀ {ω : ι → ℝ} {c c' : ℝ}, c ≤ c' →
        w271546 p (fun _ : ι => n) K ω c ≤ w271546 p (fun _ : ι => n) K ω c' :=
      fun h _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans h
    have hk' : w271546 p (fun _ : ι => n) K 1 k ≤ w271546 p (fun _ : ι => n) K 1 k' :=
      hle (by exact_mod_cast hk)
    have h0 : w783971 p K n k r ≤ w783971 p K n k' r := by
      unfold w783971
      exact Submodule.map_mono (inf_le_inf_left _
        fun _ hQ => w606670.2 fun a ha => (w606670.1 hQ a ha).trans (by exact_mod_cast hk))
    have ih := w826001 p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (hle (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem w708825 : Primrec w512239 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.nat_mul.comp Primrec.id Primrec.id)

private theorem w837072 : Primrec w494862 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id w708825)
    (Primrec.nat_mul.comp Primrec.id
      (Primrec.nat_mul.comp (Primrec.const 4) w708825))

private theorem w448408 : Primrec₂ w583147 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.succ.comp Primrec.fst))
    (Primrec.succ.comp (Primrec.nat_add.comp (w837072.comp Primrec.fst) Primrec.fst))

theorem w916489 : w493833 := by
  refine ⟨w494862, fun _ => 0, w583147, w837072.to_comp, Computable.const 0,
    w448408.to_comp, ?_⟩
  intro ι _ _ V N k T k₁ hV hk hT hk₁ a _ p _ _ τ hτ u γ P R B w248363 w937202 w261715 hB hrel z hz w398841 hPz
  have hΔ : V.Δ ≠ 0 := fun h => w398841 (by simp [h])
  have hD := w635175 V hV hΔ
  have hcard := w010418 V hV
  have h1 := Nat.mul_le_mul hT hD
  have h2 := Nat.mul_le_mul hcard (Nat.mul_le_mul_left 4 hD)
  have h3 := Nat.mul_le_mul_left a (Nat.add_le_add_right hk 1)
  obtain ⟨P', hP', w713276⟩ :=
    w947687 V k T k₁ a p τ hτ u γ P R B w248363 w937202 w261715 hB hrel z hz w398841 hPz
  refine ⟨P', w826001 p (w080701.w702044 p) 2 ?_ (V.v064536 p) τ ?_ _ 1 hP', w713276⟩
  · unfold w583147 w494862
    omega
  · intro _
    have hC : T * w565234 V + Fintype.card V.dependent * (4 * w565234 V) ≤
        w494862 N := by
      unfold w494862
      omega
    have hC' : ((T * w565234 V + Fintype.card V.dependent * (4 * w565234 V) : ℕ) : ℝ) ≤
        w494862 N := by exact_mod_cast hC
    linarith

end w439130.w611278
