module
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

private theorem w344426 (i : V.dependent)
    (s : v129527 (w080701.w702044 p) (fun _ : ι => 2)) :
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

private theorem w250067 (d D : ℝ) (hD : 0 ≤ D) :
    d + ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) ≤ d + 4 * D ∧
      d + ((p - 1 : ℕ) : ℝ) * (D / p + D / p) ≤ d + 4 * D := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((p - 1 : ℕ) : ℝ) / p ≤ 1 := (div_le_one hp).2 (by exact_mod_cast Nat.sub_le p 1)
  have h0 : 0 ≤ ((p - 1 : ℕ) : ℝ) / p := by positivity
  have e1 : ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) =
      ((p - 1 : ℕ) : ℝ) / p * (4 * D) := by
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
  exact w291888 p (w250067 p d _ (Nat.cast_nonneg _)).1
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

private theorem w572377 (L : List V.dependent)
    {s : v129527 (w080701.w702044 p) (fun _ : ι => 2)} (hs : ∀ i, w957878 p V i s = 0)
    (F : v129527 (w080701.w702044 p) (fun _ : ι => 2)) :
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

private def w919030 (L : List V.dependent) (d : ℝ) (F : v129527 (w080701.w702044 p) (fun _ : ι => 2)) :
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

private theorem w960066 (i : V.dependent) {L : List V.dependent} {d : ℝ}
    {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)} (h : w919030 p V L d F) :
    w919030 p V (i :: L) (d + 4 * w565234 V) (w279720 p V i F) := by
  obtain ⟨A, B, C, w795580, hL, rfl⟩ := h
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  obtain ⟨hE, hδ, hρ⟩ := w339273 p V h1 i
  have hD : (0 : ℝ) ≤ (w565234 V : ℝ) / p := by positivity
  have w015207 := w250067 p d _ (Nat.cast_nonneg (w565234 V))
  have hmul : ∀ a b x y, x ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 a →
      y ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 b →
        x * y ∈ w271546 p (fun _ : ι => 2) (w080701.w702044 p) 1 (a + b) :=
    fun _ _ _ _ hx hy => w294710 hx hy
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

private theorem w005969 (L L' : List V.dependent) {d : ℝ}
    {F : v129527 (w080701.w702044 p) (fun _ : ι => 2)} (h : w919030 p V L' d F) :
    w919030 p V (L ++ L') (d + L.length * (4 * w565234 V)) (w951850 p V L F) := by
  induction L with
  | nil => simpa [w951850] using h
  | cons i L ih =>
    have := w960066 p V i ih
    simp only [w951850, List.foldr_cons, List.cons_append, List.length_cons] at this ⊢
    rw [show d + ((L.length + 1 : ℕ) : ℝ) * (4 * (w565234 V : ℝ)) =
      d + L.length * (4 * w565234 V) + 4 * w565234 V by push_cast; ring]
    exact this

end w358198

private theorem w786542 {ι : Type} (p : ℕ) [Fact p.Prime] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι) :
    w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ∈
      w271546 p (fun _ : ι => 2) (w080701.w702044 p) ω 1 := by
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
  refine ⟨Submodule.mem_map.2
      ⟨X (w476218 i), Submodule.mem_inf.2 ⟨w910113.2 ?_, w606670.2 ?_⟩, ?_⟩,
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

theorem w264728 : w251658 := by
  intro ι _ _ V k T k₁
  refine ⟨((T * w565234 V + Fintype.card V.dependent * (4 * w565234 V) : ℕ) : ℝ), 0,
    fun a ha => ⟨T * w565234 V + a * (k + 1) + k₁ +
      Fintype.card V.dependent * (4 * w565234 V) + 1, ?_⟩⟩
  intro p _ hp τ hτ u γ P R B w248363 w937202 w261715 hB hrel z hz w398841 hPz
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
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
    have e : (p : ℝ) * ((V.Δ.totalDegree : ℝ) / p) = V.Δ.totalDegree :=
      mul_div_cancel₀ _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
    rw [e]
    exact_mod_cast w712956 V
  have w225853 :
      ∀ i, w957878 p V i (w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ^ a) = 0 := by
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
  have hstart : w919030 p V [] (a * (k + 1) + k₁)
      (S * ∑ i, ∑ j, B i j * (V.v064536 p i).coeff j) := by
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
  obtain ⟨A', B', C', w795580, w671926, hfin⟩ := w005969 p V L [] hstart
  have hA : ∀ i, A' i = 0 := fun i => w671926 i (by simp [w842274])
  have w976730 : w951850 p V L (V.w647281 p ^ T * P ^ a) =
      w199037 p (fun _ : ι => 2) (w080701.w702044 p) (X u) ^ a * w951850 p V L (V.w647281 p ^ T * R ^ a) +
        ∑ i, ((V.v064536 p i).coeff 1 * B' i + (V.v064536 p i).coeff 0 ^ p * C' i) := by
    rw [w275956, w083670, w572377 p V L w225853, hfin]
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

end w439130.w611278
