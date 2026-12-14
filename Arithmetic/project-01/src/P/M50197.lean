module
public import P.M98382
public import P.M86291

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w204743

open Matrix MvPolynomial

abbrev v115311 (g : ℕ) (τ : Type) := Fin (g ^ 2) × Bool × τ × Bool

variable {F E τ κ : Type} [Field F] [Fintype E] [DecidableEq E] [Fintype τ] [DecidableEq τ] {g : ℕ}
  (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (t₀ t₁ : τ)

def v922692 : Finset Bool := if t₁ = t₀ then {false} else Finset.univ

def w697876 (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) : MvPolynomial (v115311 g τ × Fin g) F :=
  if b then
    if t = t₀ then ∑ i, C ((H e ᵥ* B s) i) * X ((j, true, t, true), i)
    else if t = t₁ then ∑ i, C ((H e' ᵥ* B s) i) * X ((j, true, t, true), i)
    else ∑ i, ∑ i', X ((j, true, t, false), i) * C (B s i i') * X ((j, true, t, true), i')
  else
    if t = t₀ then C (H e ⬝ᵥ B s *ᵥ H e')
    else ∑ i, ∑ i', X ((j, false, t, false), i) * C (B s i i') * X ((j, false, t, true), i')

def v489398 (e e' : E) : MvPolynomial (v115311 g τ × Fin g) F :=
  ∑ j, ∑ b ∈ v922692 t₀ t₁, (Matrix.of fun s t => w697876 H B t₀ t₁ j b e e' t s).det

def v668546 {T : Type} [CommRing T] (x : v115311 g τ → E → T) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t : τ)
    (p : E × E) : T :=
  if b then
    if t = t₀ then (if p.1 = e then x (j, true, t, true) p.2 else 0)
    else if t = t₁ then (if p.1 = e' then x (j, true, t, true) p.2 else 0)
    else x (j, true, t, false) p.1 * x (j, true, t, true) p.2
  else
    if t = t₀ then (if p = (e, e') then 1 else 0)
    else x (j, false, t, false) p.1 * x (j, false, t, true) p.2

theorem w680937 {T T' w523590 : Type} [CommRing T] [CommRing T'] [FunLike w523590 T T'] [RingHomClass w523590 T T'] (φ : w523590)
    (x : v115311 g τ → E → T)
    (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t : τ) (p : E × E) :
    φ (v668546 t₀ t₁ x j b e e' t p) = v668546 t₀ t₁ (fun a e => φ (x a e)) j b e e' t p := by
  unfold v668546; split_ifs <;> simp

def v493246 (ε : v115311 g τ → κ) (e e' : E) : MvPolynomial ((κ × E) ⊕ (τ → E × E)) ℤ :=
  ∑ j, ∑ b ∈ v922692 t₀ t₁, ∑ q : τ → E × E,
    (∏ t, v668546 t₀ t₁ (fun a e => X (Sum.inl (ε a, e))) j b e e' t (q t)) * X (Sum.inr q)

def w689550 : MvPolynomial ((κ × E) ⊕ (τ → E × E)) ℤ →+* MvPolynomial (κ × E) F :=
  (MvPolynomial.map (aeval (v542752 B H)).toRingHom).comp (sumAlgEquiv ℤ (κ × E) (τ → E × E)).toRingHom

theorem w661047 {R A A' Z Z' : Type} [AddCommMonoid R] [Fintype A] [Fintype A'] [Fintype Z] [Fintype Z']
    (f : A → A' → Z → Z' → R) :
    ∑ i, ∑ i', ∑ a, ∑ b, f i i' a b = ∑ a, ∑ b, ∑ i, ∑ i', f i i' a b := by
  calc ∑ i, ∑ i', ∑ a, ∑ b, f i i' a b = ∑ i, ∑ a, ∑ b, ∑ i', f i i' a b :=
        Finset.sum_congr rfl fun i _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ i, ∑ i', f i i' a b := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

def w824519 (ε : v115311 g τ → κ) (v : v115311 g τ × Fin g) : MvPolynomial (κ × E) F :=
  ∑ a, C (H a v.2) * X (ε v.1, a)

theorem w479443 (ε : v115311 g τ → κ) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    aeval (w824519 H ε) (w697876 H B t₀ t₁ j b e e' t s) =
      ∑ p : E × E, v668546 t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F)) j b e e' t p *
        C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
  classical
  have lin : ∀ (a : v115311 g τ) (u : E), aeval (w824519 H ε) (∑ i, C ((H u ᵥ* B s) i) * X (a, i)) =
      ∑ p : E × E, (if p.1 = u then (X (ε a, p.2) : MvPolynomial (κ × E) F) else 0) *
        C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    intro a u
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u (fun b _ hb => by simp [hb]) (by simp)]
    dsimp only
    simp only [if_true]
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, w824519, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [dotProduct_mulVec, dotProduct, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]; ring
  have w098123 : ∀ a a' : v115311 g τ, aeval (w824519 H ε)
      (∑ i, ∑ i', X (a, i) * C (B s i i') * X (a', i')) =
      ∑ p : E × E, (X (ε a, p.1) * X (ε a', p.2) : MvPolynomial (κ × E) F) * C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    intro a a'
    rw [Fintype.sum_prod_type]
    simp only [map_sum, map_mul, aeval_C, aeval_X, algebraMap_eq, w824519]
    have hL : ∀ i i', (∑ u, C (H u i) * X (ε a, u)) * C (B s i i') * (∑ u', C (H u' i') * X (ε a', u')) =
        ∑ u, ∑ u', (X (ε a, u) * X (ε a', u') : MvPolynomial (κ × E) F) *
          (C (H u i) * (C (B s i i') * C (H u' i'))) := by
      intro i i'; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u' _ => ?_; ring
    simp only [hL]
    rw [w661047]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    simp only [dotProduct, mulVec, map_sum, map_mul, Finset.mul_sum]
  unfold w697876 v668546
  cases b
  · by_cases h₀ : t = t₀
    · simp only [h₀, if_true, Bool.false_eq_true, if_false, aeval_C, algebraMap_eq]
      rw [Finset.sum_eq_single (e, e')]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · simp only [h₀, if_false, Bool.false_eq_true]
      exact w098123 _ _
  · by_cases h₀ : t = t₀
    · simp only [h₀, if_true]; exact lin _ _
    · by_cases h₁ : t = t₁
      · subst h₁; simp only [h₀, if_true, if_false]; exact lin _ _
      · simp only [h₀, h₁, if_false, if_true]; exact w098123 _ _

theorem w077712 (ε : v115311 g τ → κ) (e e' : E) :
    aeval (w824519 H ε) (v489398 H B t₀ t₁ e e') = w689550 H B (v493246 t₀ t₁ ε e e') := by
  classical
  unfold v489398 v493246
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  rw [AlgHom.map_det]
  have hM : (aeval (w824519 H ε)).mapMatrix (Matrix.of fun s t => w697876 H B t₀ t₁ j b e e' t s) =
      Matrix.of fun s t => ∑ p : E × E, v668546 t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F))
        j b e e' t p * C (H p.1 ⬝ᵥ B s *ᵥ H p.2) := by
    refine Matrix.ext fun s t => ?_
    rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply, w479443]
  rw [hM]
  refine (w028102 (fun t p => v668546 t₀ t₁ (fun a e => (X (ε a, e) : MvPolynomial (κ × E) F))
    j b e e' t p) (fun s _ p => C (H p.1 ⬝ᵥ B s *ᵥ H p.2))).trans ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => ?_
    rw [w680937]
    simp [w689550]
  · have w573381 : w689550 (κ := κ) H B (X (Sum.inr q)) = C (v542752 B H q) := by simp [w689550]
    rw [w573381, v542752, RingHom.map_det]
    rfl

theorem w341956 (p : v115311 g τ × Fin g → F) (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    eval p (w697876 H B t₀ t₁ j b e e' t s) =
      if b then
        (if t = t₀ then H e ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i))
        else if t = t₁ then H e' ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i))
        else (fun i => p ((j, true, t, false), i)) ⬝ᵥ B s *ᵥ (fun i => p ((j, true, t, true), i)))
      else
        (if t = t₀ then H e ⬝ᵥ B s *ᵥ H e'
        else (fun i => p ((j, false, t, false), i)) ⬝ᵥ B s *ᵥ (fun i => p ((j, false, t, true), i))) := by
  unfold w697876
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  all_goals first
    | (simp [dotProduct, mulVec, Finset.mul_sum, mul_assoc]; done)
    | (rw [dotProduct_mulVec]; simp [dotProduct]; done)
    | simp

def w673055 (b : Bool) (t : τ) : ℕ :=
  if b then (if t = t₀ then 1 else if t = t₁ then 1 else 2) else (if t = t₀ then 0 else 2)

theorem w831801 (j : Fin (g ^ 2)) (b : Bool) (e e' : E) (t s : τ) :
    (w697876 H B t₀ t₁ j b e e' t s).IsHomogeneous (w673055 t₀ t₁ b t) := by
  have lin : ∀ (a : v115311 g τ) (v : Fin g → F),
      (∑ i, C (v i) * X (a, i) : MvPolynomial (v115311 g τ × Fin g) F).IsHomogeneous 1 :=
    fun a v => IsHomogeneous.sum _ _ _ fun i _ => by simpa using (isHomogeneous_C _ (v i)).mul (isHomogeneous_X F (a, i))
  have w098123 : ∀ (a a' : v115311 g τ), (∑ i, ∑ i', X (a, i) * C (B s i i') * X (a', i') :
      MvPolynomial (v115311 g τ × Fin g) F).IsHomogeneous 2 :=
    fun a a' => IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun i' _ => by
      simpa using ((isHomogeneous_X F (a, i)).mul (isHomogeneous_C _ (B s i i'))).mul (isHomogeneous_X F (a', i'))
  unfold w697876 w673055
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split_ifs
  all_goals first | exact isHomogeneous_C _ _ | exact lin _ _ | exact w098123 _ _

theorem w982793 {b : Bool} (hb : b ∈ v922692 t₀ t₁) :
    ∑ t, w673055 t₀ t₁ b t = 2 * Fintype.card τ - 2 := by
  classical
  have hn : 1 ≤ Fintype.card τ := Fintype.card_pos_iff.mpr ⟨t₀⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀)]
  have hc : ((Finset.univ : Finset τ).erase t₀).card = Fintype.card τ - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  cases b
  · rw [Finset.sum_congr rfl fun t ht => show w673055 t₀ t₁ false t = 2 by
      simp [w673055, Finset.ne_of_mem_erase ht]]
    simp only [Finset.sum_const, hc, smul_eq_mul, w673055]
    simp; omega
  · have h₁₀ : t₁ ≠ t₀ := by intro h; simp [v922692, h] at hb
    have hm : t₁ ∈ (Finset.univ : Finset τ).erase t₀ := Finset.mem_erase.mpr ⟨h₁₀, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hm]
    rw [Finset.sum_congr rfl fun t ht => show w673055 t₀ t₁ true t = 2 by
      have := Finset.ne_of_mem_erase ht; have := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
      simp [w673055, *]]
    have hn2 : 2 ≤ Fintype.card τ := by
      have := Finset.card_le_univ ({t₀, t₁} : Finset τ)
      rw [Finset.card_pair (Ne.symm h₁₀)] at this; exact this
    rw [Finset.sum_const, Finset.card_erase_of_mem hm, hc, smul_eq_mul]
    simp [w673055, h₁₀];      omega

theorem w438584 (e e' : E) : (v489398 H B t₀ t₁ e e').IsHomogeneous (2 * Fintype.card τ - 2) :=
  IsHomogeneous.sum _ _ _ fun j _ => IsHomogeneous.sum _ _ _ fun b hb => by
    rw [← w982793 t₀ t₁ hb]
    exact w469991 _ _ fun s t => w831801 H B t₀ t₁ j b e e' t s

theorem w756038 (ε : v115311 g τ → κ) (e e' : E) :
    w078959 1 (sumAlgEquiv ℤ (κ × E) (τ → E × E) (v493246 t₀ t₁ ε e e')) := by
  classical
  unfold v493246
  simp only [map_sum, map_mul, map_prod, w680937, sumAlgEquiv_X_inr, sumAlgEquiv_X_inl]
  refine w078959.v078602 _ _ fun j _ => w078959.v078602 _ _ fun b _ =>
    w078959.v078602 _ _ fun q _ => ?_
  have hw : ∀ t, w078959 0 (v668546 t₀ t₁ (fun a e => (X (ε a, e) :
      MvPolynomial (κ × E) (MvPolynomial (τ → E × E) ℤ))) j b e e' t (q t)) := by
    intro t; unfold v668546
    split_ifs
    all_goals first
      | exact w078959.v122109
      | exact w078959.v665726 0
      | exact w078959.X _
      | simpa using (w078959.X _).mul (w078959.X _)
  have := (w078959.v227210 Finset.univ (fun _ => 0) _ fun t _ => hw t).mul
    (w078959.C (σ := κ × E) (isHomogeneous_X ℤ q))
  simpa using this

theorem w326842 {k : ℕ} (I₀ : Fin k → E) (c : E → Fin k → F)
    (w107972 : ∀ e s a, H e ⬝ᵥ B s *ᵥ H a = ∑ i, c e i * (H (I₀ i) ⬝ᵥ B s *ᵥ H a))
    (w619250 : ∀ e s, H e ᵥ* B s = ∑ i, c e i • (H (I₀ i) ᵥ* B s)) (e e' : E) :
    v489398 H B t₀ t₁ e e' = ∑ i, C (c e i) * v489398 H B t₀ t₁ (I₀ i) e' := by
  unfold v489398
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine w993472 t₀ _ (fun i => Matrix.of fun s t => w697876 H B t₀ t₁ j b (I₀ i) e' t s) _
    (fun i s t ht => by simp [w697876, ht]) (fun s => ?_)
  cases b
  · simp [w697876, w107972 e s e', map_sum]
  · simp only [w697876, Matrix.of_apply, if_true, w619250 e s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

theorem w808410 {k : ℕ} (I₀ : Fin k → E) (c : E → Fin k → F)
    (w107972 : ∀ e s a, H a ⬝ᵥ B s *ᵥ H e = ∑ i, c e i * (H a ⬝ᵥ B s *ᵥ H (I₀ i)))
    (w619250 : ∀ e s, H e ᵥ* B s = ∑ i, c e i • (H (I₀ i) ᵥ* B s)) (e e' : E) :
    v489398 H B t₀ t₁ e e' = ∑ i, C (c e' i) * v489398 H B t₀ t₁ e (I₀ i) := by
  unfold v489398
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b hb => ?_
  cases b
  · refine w993472 t₀ _ (fun i => Matrix.of fun s t => w697876 H B t₀ t₁ j false e (I₀ i) t s) _
      (fun i s t ht => by simp [w697876, ht]) (fun s => ?_)
    simp [w697876, w107972 e' s e, map_sum]
  · have h₁₀ : t₁ ≠ t₀ := by intro h; simp [v922692, h] at hb
    refine w993472            t₁ _ (fun i => Matrix.of fun s t => w697876 H B t₀ t₁ j true e (I₀ i) t s) _
      (fun i s t ht => by simp [w697876, ht]) (fun s => ?_)
    simp only [w697876, Matrix.of_apply, if_true, h₁₀, if_false, w619250 e' s, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring

end w439130.w611278.w960669.w204743
