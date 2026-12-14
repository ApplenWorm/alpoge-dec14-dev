import P.M86513
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.v011509
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R] {Λ : v574918 l} {A : Subring R} {Ψ w306442 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : w427199 n R}

variable (H R) in
structure w112899 : Prop extends w161820 H R where
  w739279 : Std H
  w255345 : ∀ i j, H.wt i ≠ 0 → H.wt i + H.wt j = 0 → ∃ m ν, w129986 H i j m ν ∧ IsUnit (m : R)
  sep : ∀ a b k, H.wt a k - H.wt b k ≠ 0 → IsUnit ((H.wt a k - H.wt b k : ℤ) : R)
  str : ∀ i a b, H.L.c i a b ≠ 0 → IsUnit ((H.L.c i a b : ℤ) : R)
theorem w321958 (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → w112899 H R := by
  choose m ν hc using fun p : {p : Fin n × Fin n // H.wt p.1 ≠ 0 ∧ H.wt p.1 + H.wt p.2 = 0} => σ.w255345 p.2.1 p.2.2
  obtain ⟨c1, h1⟩ := Finite.exists_le fun p => (m p).natAbs
  obtain ⟨c2, h2⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin l => (H.wt p.1 p.2.2 - H.wt p.2.1 p.2.2).natAbs
  obtain ⟨w915672, h3⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin n => (H.L.c p.1 p.2.1 p.2.2).natAbs
  exact ⟨(w581521.w825663 H.L ℤ).det.natAbs + 3 + c1 + c2 + w915672, fun c hk R _ h => ⟨σ.w113447 (by omega) h, σ,
    fun i j a b => ⟨_, _, hc ⟨(i, j), a, b⟩, w841299 h (hc _).ne ((h1 _).trans (by omega))⟩,
    fun a b k e => w841299 h e ((h2 (a, b, k)).trans (by omega)), fun i a b e => w841299 h e ((h3 (i, a, b)).trans (by omega))⟩⟩
theorem w112899.map (γ : w112899 H R) {R' : Type} [CommRing R'] (φ : R →+* R') : w112899 H R' := by
  have k : ∀ {z : ℤ}, IsUnit (z : R) → IsUnit (z : R') := fun h => by simpa using h.map φ
  refine ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, ?_, fun i hi => ?_⟩, γ.w739279,
    fun i j a b => let ⟨m, ν, c, d⟩ := γ.w255345 i j a b; ⟨m, ν, c, k d⟩, fun a b s e => k (γ.sep a b s e), fun a b s e => k (γ.str a b s e)⟩
  · rw [w947640]; exact k (w947640 (H := H) (R := R) ▸ γ.w825663)
  · have := congrArg (Int.castRingHom R').mapMatrix (γ.w739279.w778835 i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from w689330 i] at this
    rw [w689330]; exact this
theorem w224517 (σ : Std H) (i) : ∃ j, H.wt i + H.wt j = 0 := (σ.w224517 i).imp fun _ h => h.1
theorem w964868 (e : H.wt i + H.wt j = 0) (ν) : H.wt j ⬝ᵥ ν = -(H.wt i ⬝ᵥ ν) := by rw [eq_neg_of_add_eq_zero_right e, neg_dotProduct]
theorem w532924 (e : H.wt i + H.wt j = 0) (h : H.wt i ∈ Λ) : H.wt j ∈ Λ := by rw [eq_neg_of_add_eq_zero_right e]; exact neg_mem h
theorem w885192 (e : H.wt i + H.wt j = 0) (h : H.wt i ≠ 0) : H.wt j ≠ 0 := fun a => h (by simpa [a] using e)
theorem w261365 (h : H.wt i ⬝ᵥ ν ≠ 0) : H.wt i ≠ 0 := fun a => h (by rw [a, zero_dotProduct])
theorem v105279 (c : w129986 H i j m ν) {a} (h : 0 < H.wt a ⬝ᵥ ν) : ∃ b, H.L.c i a b ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.w059037 a) a
  have z : ∀ b, H.L.c i b a = 0 := fun b => by_contra fun f => by
    have := (c.w236842 b).2; rw [H.w779923 _ _ _ f, add_dotProduct, c.two] at this; omega
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply_eq] at this
  simp [e, z, c.ne, h.ne'] at this
theorem mid (c : w129986 H i j m ν) : ∃ a, H.L.c i a j ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.w059037 i) i
  rw [H.L.jac, Finset.sum_eq_zero fun k _ => by rw [e, zero_smul], Matrix.smul_apply, Matrix.smul_apply, diagonal_apply_eq,
    c.two] at this
  simp [c.ne] at this
theorem w866594 (hi : H.wt i = 0) {a b} (h : H.L.c i a b ≠ 0) : a = b ∧ H.wt a ≠ 0 := by
  have k : ∀ {i a b}, H.wt i = 0 → H.L.c i a b ≠ 0 → a = b := fun {i a b} hi h => by_contra fun e => h (by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (H.w506135 i b hi)
    simpa [w689330, e, eq_comm] using congrFun ht a)
  obtain rfl := k hi h
  refine ⟨rfl, fun e => ?_⟩
  obtain rfl := k e (a := a) (b := i) fun f => h (by rw [H.L.alt, f, neg_zero])
  have := H.L.alt a a a
  omega
theorem w028367 (i) : ad H.L R (Pi.single i 1) *ᵥ Pi.single i 1 = 0 := funext fun a => by
  have := H.L.alt i i a
  simp [w689330, show H.L.c i a i = 0 by omega]
theorem v345744 (h : ∀ a, a ≠ i → g a j = 0) : g *ᵥ Pi.single j 1 = g i j • (Pi.single i 1 : w295602 n R) := funext fun a => by
  by_cases e : a = i
  · simp [e]
  · simp [e, h a e]
theorem w665387 (d : Fin n → R) (i) : diagonal d *ᵥ Pi.single i 1 = d i • (Pi.single i 1 : w295602 n R) := by
  rw [v345744 (g := diagonal d) (i := i) fun a h => diagonal_apply_ne _ h, diagonal_apply_eq]

def v157470 (u : Fin l → Rˣ) (v : Fin l → ℤ) : Rˣ := ∏ k, u k ^ v k
variable {u : Fin l → Rˣ}
theorem w679042 (u : Fin l → Rˣ) (v w) : v157470 u (v + w) = v157470 u v * v157470 u w := by simp [v157470, _root_.zpow_add, Finset.prod_mul_distrib]
theorem w378349 (u : Fin l → Rˣ) : v157470 u 0 = 1 := by simp [v157470]
theorem w256484 (u u' : Fin l → Rˣ) (v) : v157470 (u * u') v = v157470 u v * v157470 u' v := by simp [v157470, mul_zpow, Finset.prod_mul_distrib]
theorem w408466 (u : Fin l → Rˣ) (k) : v157470 u (Pi.single k 1) = u k := by
  rw [v157470, Finset.prod_eq_single k (fun b _ h => by simp [h]) (by simp)]; simp
theorem w341480 {S : Subgroup Rˣ} (h : ∀ k, u k ∈ S) (v) : v157470 u v ∈ S := prod_mem fun k _ => zpow_mem (h k) _
theorem w232163 (ν v : Fin l → ℤ) (w : Rˣ) : v157470 (fun k => w ^ ν k) v = w ^ (v ⬝ᵥ ν) := by
  have : ∀ (s : Finset (Fin l)) (f : Fin l → ℤ), w ^ (∑ k ∈ s, f k) = ∏ k ∈ s, w ^ f k := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, _root_.zpow_add, ih]
  simp only [v157470, dotProduct, this, ← _root_.zpow_mul, mul_comm]
variable (H) in
def w150603 (u : Fin l → Rˣ) : w427199 n R := diagonal fun a => (v157470 u (H.wt a) : R)
theorem w119666 (u u' : Fin l → Rˣ) : w150603 H u * w150603 H u' = w150603 H (u * u') := by simp [w150603, w256484]
theorem w241829 : w150603 H (1 : Fin l → Rˣ) = 1 := by simp [w150603, v157470]
theorem w798973 (u : Fin l → Rˣ) : w150603 H u * w150603 H u⁻¹ = 1 := by rw [w119666, mul_inv_cancel, w241829]
theorem w495937 (ν) (w : Rˣ) : H.w857491 ν w = w150603 H fun k => w ^ ν k := by simp only [w555103.w857491, w150603, w232163]
theorem w468405 : g ∈ T H A ↔ ∃ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) ∧ g = w150603 H u := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold T at h
    induction h using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨ν, w, a, b, rfl⟩ := h
      exact ⟨_, fun k => zpow_mem (show w ∈ A.toSubmonoid.units from ⟨a, b⟩) _, w495937 ν w⟩
    | one => exact ⟨1, fun _ => one_mem _, w241829.symm⟩
    | mul _ _ _ _ a b =>
      obtain ⟨u, a, rfl⟩ := a
      obtain ⟨v, b, rfl⟩ := b
      exact ⟨u * v, fun k => mul_mem (a k) (b k), w119666 u v⟩
  · rintro ⟨u, h, rfl⟩
    have : ∀ s : Finset (Fin l), (diagonal fun a => ((∏ k ∈ s, u k ^ H.wt a k : Rˣ) : R)) ∈ T H A := fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using one_mem _
      | cons k s _ ih =>
        have m : H.w857491 (Pi.single k 1) (u k) ∈ T H A := Submonoid.subset_closure ⟨Pi.single k 1, u k, (h k).1, (h k).2, rfl⟩
        convert mul_mem m ih using 1
        simp only [w555103.w857491, diagonal_mul_diagonal, Finset.prod_cons, Units.val_mul, dotProduct_single, mul_one]
    exact this _
theorem w954821 (u : Fin l → Rˣ) : w150603 H u ∈ T H (⊤ : Subring R) := w468405.2 ⟨u, fun _ => ⟨trivial, trivial⟩, rfl⟩
theorem w537533 (u : Fin l → Rˣ) (i) : w150603 H u * ad H.L R (Pi.single i 1) = (v157470 u (H.wt i) : R) • (ad H.L R (Pi.single i 1) * w150603 H u) := by
  rw [w689330]; ext a b
  by_cases e : H.L.c i a b = 0
  · simp [w150603, e]
  · simp only [w150603, diagonal_mul, mul_diagonal, Matrix.smul_apply, H.w779923 _ _ _ e, w679042, Units.val_mul, smul_eq_mul]; ring
theorem w971572 (u : Fin l → Rˣ) (i) (a : R) : w150603 H u * x H i a = x H i (v157470 u (H.wt i) * a) * w150603 H u := w287013 (w537533 u i) a
theorem w590619 (u : Fin l → Rˣ) (i) (a : R) : x H i a * w150603 H u = w150603 H u * x H i ((v157470 u (H.wt i))⁻¹.1 * a) := by
  rw [w971572, Units.mul_inv_cancel_left]
theorem w713257 (u : Fin l → Rˣ) : w954675 H.L (w150603 H u) := w033987 fun i => by
  rw [w537533, w150603, w665387, w758509, smul_mul_assoc]

theorem w676317 {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Ψ) (ha : a ∈ A) : x H i a ∈ U H A Ψ := Submonoid.subset_closure ⟨i, h, h', a, ha, rfl⟩
theorem w341660 (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ w306442) : g ∈ U H A w306442 :=
  (show U H A Ψ ≤ U H A w306442 from Submonoid.closure_mono fun _ ⟨i, a, b, c⟩ => ⟨i, a, h i a b, c⟩) hg
theorem w466153 (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) : g ∈ w938593 H Λ A ν := w341660 hg h
theorem w202949 (h : g ∈ T H A) : g ∈ G H Λ A := (le_sup_left : T H A ≤ T H A ⊔ U H A Λ) h
theorem w808477 {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Λ) (ha : a ∈ A) : x H i a ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (w676317 h h' ha)
theorem w828747 (h : g ∈ w938593 H Λ A ν) : g ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (w341660 h fun _ _ a => a.1)
theorem w747137 {a : R} (h' : H.wt i ∈ Λ) (h : 0 < H.wt i ⬝ᵥ ν) (ha : a ∈ A) : x H i a ∈ w938593 H Λ A ν :=
  w676317 (Ψ := {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}) (w261365 h.ne') ⟨h', h⟩ ha
theorem w378753 {P : w427199 n R → Prop} (o : P 1) (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, P (x H i a))
    (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ U H A Ψ) : P g := by
  let S : Submonoid (w427199 n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, o⟩
  have : U H A Ψ ≤ S := Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d)
  exact this h
theorem w838960 {P : w427199 n R → Prop} (t : ∀ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) → P (w150603 H u))
    (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, P (x H i a)) (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ G H Λ A) : P g := by
  let S : Submonoid (w427199 n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, by
    show P 1; rw [← w241829 (H := H)]; exact t 1 fun _ => one_mem _⟩
  have : G H Λ A ≤ S := sup_le (fun _ h => by obtain ⟨u, a, rfl⟩ := w468405.1 h; exact t u a)
    (Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d))
  exact this h
theorem w515524 {A' : Subring R} (k : A ≤ A') (h : g ∈ G H Λ A) : g ∈ G H Λ A' :=
  w838960 (P := (· ∈ G H Λ A')) (fun u a => w202949 (w468405.2 ⟨u, fun s => ⟨k (a s).1, k (a s).2⟩, rfl⟩)) (fun _ a b _ c => w808477 a b (k c))
    (fun _ _ => mul_mem) h
theorem w418142 (S : Submonoid (w427199 n R)) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, ∃ y ∈ S, g * x H i a = y * g)
    (hu : g' ∈ U H A Ψ) : ∃ y ∈ S, g * g' = y * g :=
  w378753 (P := fun u => ∃ y ∈ S, g * u = y * g) ⟨1, one_mem _, by simp⟩ h (fun a b ⟨y, w223984, y2⟩ ⟨z, w617143, w020316⟩ =>
    ⟨y * z, mul_mem w223984 w617143, by rw [← mul_assoc, y2, mul_assoc, w020316, mul_assoc]⟩) hu
theorem w793776 (h : g ∈ T H A) (hu : g' ∈ U H A Ψ) : ∃ y ∈ U H A Ψ, g * g' = y * g := by
  obtain ⟨u, a, rfl⟩ := w468405.1 h
  exact w418142 _ (fun i b c d e => ⟨_, w676317 b c (mul_mem (w341480 a _).1 e), w971572 u i d⟩) hu
theorem w296321 (h : g ∈ T H A) : ∃ g' ∈ T H A, g * g' = 1 := by
  obtain ⟨u, a, rfl⟩ := w468405.1 h
  exact ⟨_, w468405.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩, w798973 u⟩
theorem w528672 (γ : w161820 H R) (h : H.wt i ≠ 0) (a : R) : x H i a * x H i (-a) = 1 := by rw [γ.w843118 h, add_neg_cancel, v757584]
theorem w962140 {a b a' b' : w427199 n R} (h : a * a' = 1) (h' : b * b' = 1) : a * b * (b' * a') = 1 := by
  rw [mul_assoc, ← mul_assoc b, h', one_mul, h]
theorem w340419 (γ : w161820 H R) (h : g ∈ U H A Ψ) : ∃ g' ∈ U H A Ψ, g * g' = 1 :=
  w378753 (P := fun g => ∃ g' ∈ U H A Ψ, g * g' = 1) ⟨1, one_mem _, one_mul _⟩ (fun _ a b c d => ⟨_, w676317 a b (neg_mem d), w528672 γ a c⟩)
    (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, w962140 b d⟩) h
theorem w086024 (γ : w161820 H R) (h : g ∈ G H Λ A) : ∃ g' ∈ G H Λ A, g * g' = 1 :=
  w838960 (P := fun g => ∃ g' ∈ G H Λ A, g * g' = 1) (fun u a => ⟨_, w202949 (w468405.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩), w798973 u⟩)
    (fun _ a b c d => ⟨_, w808477 a b (neg_mem d), w528672 γ a c⟩) (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, w962140 b d⟩) h
theorem w165530 (γ : w161820 H R) (h : g ∈ G H Λ A) : w954675 H.L g :=
  w838960 (fun u _ => w713257 u) (fun _ a _ c _ => γ.w335191 a c) (fun _ _ => w954675.mul) h
theorem w361759 (h : 0 ∈ Ψ) (d : Fin n → R) : diagonal d ∈ w681938 H R Ψ := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e] using h)
theorem w433694 (h : g ∈ G H Λ A) : g ∈ w681938 H R Λ :=
  w838960 (P := (· ∈ w681938 H R Λ)) (fun _ _ => w361759 (zero_mem Λ) _) (fun i _ b c _ => by
    show x H i c ∈ _
    rw [x, pow_two (ad H.L R (Pi.single i 1))]
    exact add_mem (add_mem (w361759 (zero_mem Λ) _) (Submodule.smul_mem _ _ (w911262 b)))
      (Submodule.smul_mem _ _ (w680974 (w911262 b) (w911262 b) fun _ a _ b => add_mem a b)))
    (fun _ _ a b => w680974 a b fun _ a _ b => add_mem a b) h
theorem w740360 (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (w412881 A h2 Λ).ge h
  exact (g a b).2

theorem w112899.tor (γ : w112899 H R) (h : w954675 H.L g) (e : g * g' = 1) (s : g ∈ w681938 H R {0}) (ha : ∀ i, g i i ∈ A) : g ∈ T H A := by
  have s1 : ∀ a b, H.wt a ≠ H.wt b → g a b = 0 := fun a b f => s a b (sub_ne_zero.2 f)
  have s2 : ∀ a b, H.wt a ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one a b z f)
  have w624511 : ∀ a b, H.wt b ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one b a z.symm f).symm
  have c0 : ∀ i, H.wt i = 0 → g *ᵥ Pi.single i 1 = Pi.single i 1 := fun i hi => sub_eq_zero.1 (γ.inj (by
    have d : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
      rw [w689330]; ext a b
      by_cases f : a = b
      · simp [f]
      · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (w866594 hi z).1]
    have z : ∀ a, H.wt a = 0 → H.L.c i a a = 0 := fun a f => by_contra fun z => (w866594 hi z).2 f
    rw [w550753, h.w819044 e, show g * ad H.L R (Pi.single i 1) = ad H.L R (Pi.single i 1) * g from ?_, mul_assoc, e, mul_one, sub_self]
    rw [d]; ext a b
    rw [mul_diagonal, diagonal_mul]
    by_cases f : a = b
    · rw [f, mul_comm]
    by_cases f1 : H.wt a = 0
    · by_cases f2 : H.wt b = 0
      · simp [z a f1, z b f2]
      · simp [w624511 a b f2 f]
    · simp [s2 a b f1 f]))
  have d0 : ∀ a b, a ≠ b → g a b = 0 := fun a b f => by
    by_cases f2 : H.wt b = 0
    · simpa [f] using congrFun (c0 b f2) a
    · exact w624511 a b f2 f
  have d1 : ∀ a, H.wt a = 0 → g a a = 1 := fun a f => by simpa using congrFun (c0 a f) a
  obtain ⟨d, rfl⟩ : ∃ d, g = diagonal d := ⟨fun a => g a a, Matrix.ext fun a b => by
    by_cases f : a = b
    · simp [f]
    · simp [f, d0 a b f]⟩
  simp only [diagonal_apply_eq] at d1 ha
  have mu : ∀ {i a b}, H.L.c i a b ≠ 0 → d a = d i * d b := fun {i a b} f => (γ.str _ _ _ f).mul_left_cancel (by
    have := h (Pi.single i 1)
    rw [w665387, w758509, w689330] at this
    have := congrFun (congrFun this a) b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, map_apply, diagonal_apply_eq, smul_eq_mul] at this
    linear_combination this)
  have op : ∀ {i j}, H.wt i + H.wt j = 0 → d i * d j = 1 := fun {i j} f => by
    by_cases z : H.wt i = 0
    · rw [d1 i z, d1 j (by simpa [z] using f), one_mul]
    obtain ⟨_, _, c, -⟩ := γ.w255345 i j z f
    obtain ⟨a, k⟩ := mid c
    rw [← mu k, d1 a ((H.w779923 _ _ _ k).trans f)]
  choose b hb using γ.w739279.base.1
  choose o ho using w224517 γ.w739279
  let u : Fin l → Rˣ := fun k => ⟨d (b k), d (o (b k)), op (ho _), (mul_comm _ _).trans (op (ho _))⟩
  have w571971 : ∀ {i j}, H.wt i + H.wt j = 0 → d i = v157470 u (H.wt i) → d j = v157470 u (H.wt j) := fun {i j} f k =>
    (v157470 u (H.wt i)).isUnit.mul_left_cancel (by rw [← Units.val_mul, ← w679042, f, w378349, ← k, op f, Units.val_one])
  have key : ∀ N : ℕ, ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 < N → d i = v157470 u (H.wt i) := fun N => by
    induction N with
    | zero => exact fun i a c => (c.not_ge (dotProduct_nonneg_of_nonneg a zero_le_one)).elim
    | succ N ih =>
      intro i a c
      by_cases z : H.wt i = 0
      · rw [d1 i z, z, w378349, Units.val_one]
      obtain ⟨_, ν, cr, -⟩ := γ.w255345 i _ z (ho i)
      obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
        by_contra! f
        have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
        rw [cr.two] at this; omega
      have w456038 : 0 < ν k := pos_of_mul_pos_right hk (a k)
      have w475049 : 0 < H.wt i k := pos_of_mul_pos_left hk w456038.le
      obtain ⟨s, hs⟩ := v105279 cr (a := b k) (by rw [hb]; simpa using w456038)
      have e1 := H.w779923 _ _ _ hs
      have e2 : H.wt (o s) = H.wt i - Pi.single k 1 := by rw [eq_neg_of_add_eq_zero_right (ho s), ← hb, e1]; abel
      have := w571971 ((add_comm _ _).trans (ho s)) (ih (o s) (fun t => by
        have : 0 ≤ H.wt i t := a t
        rw [e2]
        show (0 : ℤ) ≤ H.wt i t - (Pi.single k 1 : Fin l → ℤ) t
        rw [Pi.single_apply]
        split_ifs with f
        · subst f; omega
        · omega) (by rw [e2, sub_dotProduct, single_dotProduct]; simp only [Pi.one_apply]; omega))
      exact (v157470 u (H.wt s)).isUnit.mul_right_cancel (by rw [← Units.val_mul, ← w679042, ← e1, hb, w408466, ← this, ← mu hs])
  have w475049 : ∀ i, 0 ≤ H.wt i → d i = v157470 u (H.wt i) := fun i a => key ((H.wt i ⬝ᵥ 1).toNat + 1) i a (by omega)
  refine w468405.2 ⟨u, fun k => ⟨ha _, ha _⟩, congrArg _ (funext fun i => (γ.w739279.base.2 i).elim (w475049 i) fun a => ?_)⟩
  exact w571971 ((add_comm _ _).trans (ho i)) (w475049 _ (by rw [eq_neg_of_add_eq_zero_right (ho i)]; exact neg_nonneg.2 a))

end w581521.w476069.v011509
