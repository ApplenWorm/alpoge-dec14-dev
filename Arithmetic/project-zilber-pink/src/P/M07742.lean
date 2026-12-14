import Mathlib
import P.M19799
import P.M67109
set_option autoImplicit false
noncomputable section

namespace w581521.w476069.w886635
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

end w581521.w476069.w886635

namespace w581521.w476069
open Matrix
open w692049 (w555103)

variable {n l : ℕ} {O : Type} [CommRing O]

def w999952 (J : Ideal O) (M : w427199 n O) : Prop := ∀ i j, M i j ∈ J
def w215794 (J : Ideal O) (v : w295602 n O) : Prop := ∀ i, v i ∈ J

section w013848
variable {J J' : Ideal O} {M N : w427199 n O}
theorem w541159 (h : w999952 J M) (h' : w999952 J N) : w999952 J (M + N) := fun i j => by
  rw [Matrix.add_apply]; exact J.add_mem (h i j) (h' i j)
theorem w796159 (h : w999952 J M) (h' : w999952 J N) : w999952 J (M - N) := fun i j => by
  rw [Matrix.sub_apply]; exact J.sub_mem (h i j) (h' i j)
theorem w299079 : w999952 J (0 : w427199 n O) := fun i j => by rw [Matrix.zero_apply]; exact J.zero_mem
theorem w937154 (w513829 : J ≤ J') (h : w999952 J M) : w999952 J' M := fun i j => w513829 (h i j)
theorem w818288 (h : w999952 J M) (h' : w999952 J' N) : w999952 (J * J') (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k j)
theorem w521075 (h' : w999952 J N) : w999952 J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h' k j)
theorem w393364 (h : w999952 J M) : w999952 J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem w463354 {a : O} (ha : a ∈ J) (M : w427199 n O) : w999952 J (a • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact J.mul_mem_right _ ha
theorem w052423 {L : List (w427199 n O)} (h : ∀ M ∈ L, w999952 J M) : w999952 J L.sum := by
  induction L with
  | nil => exact w299079
  | cons M L ih =>
    rw [List.sum_cons]
    exact w541159 (h M List.mem_cons_self) (ih fun N hN => h N (List.mem_cons_of_mem _ hN))
theorem w730868 (h : w999952 J M) (v : w295602 n O) : w215794 J (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem w271755 {v : w295602 n O} (h : w999952 J M) (h' : w215794 J' v) : w215794 (J * J') (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k)
end w013848

section X
variable (H : w555103 n l)

def w885209 (h2 : O) (i : Fin n) (a : O) : w427199 n O :=
  1 + a • ad H.L O (Pi.single i 1) + (h2 * a ^ 2) • ad H.L O (Pi.single i 1) ^ 2
def w201923 (h2 : O) (L : List (Fin n)) (a : Fin n → O) : w427199 n O := (L.map fun i => w885209 H h2 i (a i)).prod

variable {H} {I : Ideal O} {h2 : O}

theorem w097311 {a : O} (ha : a ∈ I) (i : Fin n) : w999952 I (w885209 H h2 i a - 1) := by
  rw [w885209, add_assoc, add_sub_cancel_left]
  exact w541159 (w463354 ha _) (w463354 (I.mul_mem_left _ (I.pow_mem_of_mem ha 2 two_pos)) _)

theorem w854068 (L : List (Fin n)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) : w999952 I (w201923 H h2 L a - 1) := by
  induction L with
  | nil => simp only [w201923, List.map_nil, List.prod_nil, sub_self]; exact w299079
  | cons i L ih =>
    simp only [w201923, List.map_cons, List.prod_cons] at ih ⊢
    rw [show w885209 H h2 i (a i) * (L.map fun i => w885209 H h2 i (a i)).prod - 1 =
      (w885209 H h2 i (a i) - 1) * (L.map fun i => w885209 H h2 i (a i)).prod + ((L.map fun i => w885209 H h2 i (a i)).prod - 1) by noncomm_ring]
    exact w541159 (w393364 (w097311 (ha i) i)) ih

theorem w342356 {a b : O} {m : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hab : a - b ∈ I ^ m) (i : Fin n) :
    w999952 (I ^ (m + 1)) (w885209 H h2 i a - w885209 H h2 i b - (a - b) • ad H.L O (Pi.single i 1)) := by
  have e : w885209 H h2 i a - w885209 H h2 i b - (a - b) • ad H.L O (Pi.single i 1) =
      (h2 * (a + b) * (a - b)) • ad H.L O (Pi.single i 1) ^ 2 := by
    simp only [w885209]; module
  rw [e]
  refine w463354 ?_ _
  rw [pow_succ, mul_comm (h2 * (a + b)) (a - b)]
  exact Ideal.mul_mem_mul hab (I.mul_mem_left _ (I.add_mem ha hb))

theorem w039214 (L : List (Fin n)) {a b : Fin n → O} {m : ℕ} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) : w999952 (I ^ (m + 1)) (w201923 H h2 L a - w201923 H h2 L b -
      (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum) := by
  induction L with
  | nil => simp only [w201923, List.map_nil, List.prod_nil, List.sum_nil, sub_self]; exact w299079
  | cons i L ih =>
    simp only [w201923, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    set P := (L.map fun i => w885209 H h2 i (a i)).prod
    set Q := (L.map fun i => w885209 H h2 i (b i)).prod
    set S := (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum
    set X := w885209 H h2 i (a i)
    set Y := w885209 H h2 i (b i)
    set D := (a i - b i) • ad H.L O (Pi.single i 1)
    have hS : w999952 (I ^ m) S := w052423 fun M hM => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
      exact w463354 (hab j) _
    have hPQ : w999952 (I ^ m) (P - Q) := by
      rw [show P - Q = (P - Q - S) + S by abel]
      exact w541159 (w937154 (Ideal.pow_le_pow_right m.le_succ) ih) hS
    rw [show X * P - Y * Q - (D + S) = (X - Y - D) * P + D * (P - 1) + (Y - 1) * (P - Q) + (P - Q - S) by noncomm_ring]
    refine w541159 (w541159 (w541159 (w393364 (w342356 (ha i) (hb i) (hab i) i)) ?_) ?_) ih
    · rw [smul_mul_assoc, pow_succ]
      intro r s
      rw [Matrix.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_mul (hab i) (w521075 (w854068 L ha) r s)
    · rw [pow_succ']
      exact w818288 (w097311 (hb i) i) hPQ
end X

section w111766
variable {H : w555103 n l}

theorem w881886 {k m i : Fin n} (hk : H.wt k = 0) (hm : m ≠ i) : H.L.c k m i = 0 := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (H.w506135 k i hk)
  have := congrFun hr m
  simp [ad, Pi.single_apply, hm, mulVec, dotProduct] at this
  simpa [eq_comm] using this

theorem w912107 (x y : w295602 n O) : ad H.L O x *ᵥ y = -(ad H.L O y *ᵥ x) := by
  ext m
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Pi.neg_apply,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [H.L.alt j k m]; push_cast; ring

theorem w637531 (y : w295602 n O) (m i : Fin n) : ad H.L O y m i = ∑ k, y k * (H.L.c k m i : O) := by
  simp [ad, Matrix.sum_apply]

theorem w308114 {y₀ : w295602 n O} (hy : w111766 H y₀) (i : Fin n) :
    ad H.L O y₀ *ᵥ Pi.single i 1 = ad H.L O y₀ i i • Pi.single i 1 := by
  ext m
  rw [mulVec_single_one]
  by_cases hm : m = i
  · subst hm; simp
  · simp only [Pi.smul_apply, Pi.single_apply, hm, if_false, smul_eq_mul, mul_zero, transpose_apply]
    show ad H.L O y₀ m i = 0
    rw [w637531]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : H.wt k = 0
    · rw [w881886 hk hm]; simp
    · rw [hy k hk, zero_mul]

theorem w409806 {y₀ : w295602 n O} (hy : w111766 H y₀) (i : Fin n) :
    ad H.L O (Pi.single i 1) *ᵥ y₀ = -(ad H.L O y₀ i i • Pi.single i 1) := by
  rw [w912107, w308114 hy]
end w111766

section w851393
variable (H : w555103 n l)
def w206962 : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0).toList
def w790981 (h2 : O) (y : w295602 n O) (a : Fin n → O) : w295602 n O := w201923 H h2 (w206962 H) a *ᵥ y
def w339249 (h2 : O) (y₀ y : w295602 n O) (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 then a i + Ring.inverse (ad H.L O y₀ i i) * w790981 H h2 y a i else 0
variable {H}

theorem w082942 (L : List (Fin n)) (f : Fin n → w427199 n O) (v : w295602 n O) :
    (L.map f).sum *ᵥ v = (L.map fun j => f j *ᵥ v).sum := by
  induction L with
  | nil => simp
  | cons j L ih => simp [add_mulVec, ih]

theorem w973024 (d : O) (M : w427199 n O) (v : w295602 n O) : (d • M) *ᵥ v = d • (M *ᵥ v) := by
  ext m; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem w539158 {y₀ : w295602 n O} (hy : w111766 H y₀) (d : Fin n → O) :
    ((w206962 H).map fun j => d j • ad H.L O (Pi.single j 1)).sum *ᵥ y₀ = fun i =>
      if H.wt i ≠ 0 then -(d i * ad H.L O y₀ i i) else 0 := by
  rw [w082942]
  simp only [w973024, w409806 hy, w206962, Finset.sum_toList]
  ext m
  simp [Finset.sum_apply, Pi.single_apply]
  split_ifs <;> simp

theorem w321206 (I : Ideal O) [IsAdicComplete I O] {h2 : O} (h2s : 2 * h2 = 1) (y₀ y : w295602 n O) (hy0 : w111766 H y₀)
    (hu : ∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) (hy : ∀ i, (y - y₀) i ∈ I) :
    ∃ k ∈ H.K (⊤ : Subring O), w095252 I k 1 ∧ w111766 H (k *ᵥ y) := by
  classical
  have w669937 : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, w339249 H h2 y₀ y a i ∈ I := by
    intro a ha i
    simp only [w339249]
    split_ifs with hi
    · refine I.add_mem (ha i) (I.mul_mem_left _ ?_)
      have e : w790981 H h2 y a = (w201923 H h2 (w206962 H) a - 1) *ᵥ y + (y - y₀) + y₀ := by
        simp only [w790981, sub_mulVec, one_mulVec]; abel
      rw [e, Pi.add_apply, Pi.add_apply, hy0 i hi, add_zero]
      exact I.add_mem (w730868 (w854068 _ ha) y i) (hy i)
    · exact I.zero_mem
  have w568790 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, w339249 H h2 y₀ y a i - w339249 H h2 y₀ y b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [w339249]
    split_ifs with hi
    · set S := ((w206962 H).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum with w677583
      have hS : w999952 (I ^ m) S := w052423 fun M hM => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
        exact w463354 (hab j) _
      have e : w790981 H h2 y a - w790981 H h2 y b = (w201923 H h2 (w206962 H) a - w201923 H h2 (w206962 H) b - S) *ᵥ y +
          S *ᵥ (y - y₀) + S *ᵥ y₀ := by
        simp only [w790981, sub_mulVec, mulVec_sub]; abel
      have e' := congrFun e i
      simp only [Pi.sub_apply, Pi.add_apply] at e'
      have hR : ((w201923 H h2 (w206962 H) a - w201923 H h2 (w206962 H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i ∈ I ^ (m + 1) :=
        Ideal.add_mem _ (w730868 (w039214 _ ha hb hab) y i) (by rw [pow_succ]; exact w271755 hS hy i)
      have w230680 : (S *ᵥ y₀) i = -((a i - b i) * ad H.L O y₀ i i) := by
        rw [w677583, w539158 hy0]; simp [hi]
      have hinv : Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i = 1 := Ring.inverse_mul_cancel _ (hu i hi)
      have : a i + Ring.inverse (ad H.L O y₀ i i) * w790981 H h2 y a i - (b i + Ring.inverse (ad H.L O y₀ i i) * w790981 H h2 y b i) =
          Ring.inverse (ad H.L O y₀ i i) * (((w201923 H h2 (w206962 H) a - w201923 H h2 (w206962 H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i) +
          (a i - b i) * (1 - Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i) := by
        have e2 : w790981 H h2 y a i = w790981 H h2 y b i + (((w201923 H h2 (w206962 H) a - w201923 H h2 (w206962 H) b - S) *ᵥ y) i +
          (S *ᵥ (y - y₀)) i) + -((a i - b i) * ad H.L O y₀ i i) := by rw [← w230680]; linear_combination e'
        rw [e2]; ring
      rw [this, hinv, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hR
    · simp
  let sq : ℕ → Fin n → O := fun k => (w339249 H h2 y₀ y)^[k] 0
  have w382194 : ∀ k, sq (k + 1) = w339249 H h2 y₀ y (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have w939158 : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [w382194]; exact w669937 _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [w382194, zero_add, pow_one]; exact I.sub_mem (w669937 _ (w939158 0) i) (w939158 0 i)
    | succ k ih =>
      intro i
      have := w568790 (k + 1) (sq (k + 1)) (sq k) (w939158 _) (w939158 _) ih i
      rwa [← w382194 (k + 1), ← w382194 k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have w245098 : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} w062960 => by
      rw [w245098]; rw [← neg_sub]; exact neg_mem (hc m k w062960 i))
    exact ⟨L, fun k => (w245098 _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have w251804 : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (w939158 1 i) this
  have hfix : ∀ i, w339249 H h2 y₀ y L i = L i := by
    intro i
    rw [← sub_eq_zero]
    refine IsHausdorff.haus' (I := I) _ fun k => (w245098 _ _ _).2 ?_
    rw [sub_zero, show w339249 H h2 y₀ y L i - L i = (w339249 H h2 y₀ y L i - w339249 H h2 y₀ y (sq k) i) + (sq (k + 1) i - L i) by
      rw [w382194]; ring]
    refine add_mem (Ideal.pow_le_pow_right k.le_succ (w568790 k L (sq k) w251804 (w939158 k) (fun j => ?_) i))
      (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
    rw [← neg_sub]; exact neg_mem (hL j k)
  refine ⟨w201923 H h2 (w206962 H) L, ?_, fun i j => w854068 _ w251804 i j, fun i hi => ?_⟩
  · refine Submonoid.list_prod_mem _ fun g hg => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have hj' : H.wt j ≠ 0 := by simpa [w206962] using hj
    exact Submonoid.subset_closure (Or.inr ⟨j, hj', L j, trivial, h2, h2s, rfl⟩)
  · have h := hfix i
    simp only [w339249, hi, ne_eq, not_false_eq_true, if_true, add_eq_left] at h
    have h' := congrArg (ad H.L O y₀ i i * ·) h
    simp only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hu i hi), one_mul] at h'
    exact h'
end w851393

section w680269
open w581521.L w581521.w476069.w886635
variable {H : w555103 n l}

theorem w333262 (I : Ideal O) [IsAdicComplete I O] (Φ : (Fin n → O) → Fin n → O)
    (w669937 : ∀ a, (∀ i, a i ∈ I) → ∀ i, Φ a i ∈ I)
    (w568790 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, Φ a i - Φ b i ∈ I ^ (m + 1)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ Φ L = L := by
  let sq : ℕ → Fin n → O := fun k => Φ^[k] 0
  have w382194 : ∀ k, sq (k + 1) = Φ (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have w939158 : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [w382194]; exact w669937 _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [w382194, zero_add, pow_one]; exact I.sub_mem (w669937 _ (w939158 0) i) (w939158 0 i)
    | succ k ih =>
      intro i
      have := w568790 (k + 1) (sq (k + 1)) (sq k) (w939158 _) (w939158 _) ih i
      rwa [← w382194 (k + 1), ← w382194 k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have w245098 : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} w062960 => by
      rw [w245098]; rw [← neg_sub]; exact neg_mem (hc m k w062960 i))
    exact ⟨L, fun k => (w245098 _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have w251804 : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (w939158 1 i) this
  refine ⟨L, w251804, funext fun i => ?_⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := I) _ fun k => (w245098 _ _ _).2 ?_
  rw [sub_zero, show Φ L i - L i = (Φ L i - Φ (sq k) i) + (sq (k + 1) i - L i) by rw [w382194]; ring]
  refine add_mem (Ideal.pow_le_pow_right k.le_succ (w568790 k L (sq k) w251804 (w939158 k) (fun j => ?_) i))
    (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
  rw [← neg_sub]; exact neg_mem (hL j k)

theorem w157773 (γ : w161820 H O) (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0) (a : Fin n → O) :
    w201923 H (Ring.inverse 2) L a * w201923 H (Ring.inverse 2) L.reverse (-a) = 1 := by
  induction L with
  | nil => simp [w201923]
  | cons i L ih =>
    have hx : w885209 H (Ring.inverse 2) i (a i) * w885209 H (Ring.inverse 2) i ((-a) i) = 1 :=
      w528672 γ (hL i List.mem_cons_self) (a i)
    have ih' := ih fun j hj => hL j (List.mem_cons_of_mem _ hj)
    simp only [w201923, List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at ih' ⊢
    rw [mul_assoc, ← mul_assoc (List.prod _), ih', one_mul, hx]

theorem w258442 {Λ : v574918 l} (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0 ∧ H.wt i ∈ Λ) (a : Fin n → O) :
    w201923 H (Ring.inverse 2) L a ∈ G H Λ (⊤ : Subring O) := by
  refine Submonoid.list_prod_mem _ fun g hg => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
  exact w808477 (hL j hj).1 (hL j hj).2 (Subring.mem_top _)

theorem w727334 {j k : Fin n} (h : H.wt j + H.wt k ≠ 0) : w581521.w825663 H.L O j k = 0 := by
  have : (H.L.c j * H.L.c k).trace = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_contra w713276
    have h1 := H.w779923 j b a (left_ne_zero_of_mul w713276)
    have h2 := H.w779923 k a b (right_ne_zero_of_mul w713276)
    exact h (funext fun t => by
      have e1 := congrFun h1 t
      have e2 := congrFun h2 t
      simp only [Pi.add_apply, Pi.zero_apply] at e1 e2 ⊢
      omega)
  simp [w581521.w825663, this]

theorem w514583 (j k : Fin n) : (ad H.L O (Pi.single j 1) * ad H.L O (Pi.single k 1)).trace = w581521.w825663 H.L O j k := by
  rw [← w891079, single_one_dotProduct, mulVec_single_one]; rfl

theorem w961532 {k : Fin n} (hk : H.wt k ≠ 0) (v : Fin n → O) : (diagonal v * ad H.L O (Pi.single k 1)).trace = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.diag_apply, diagonal_mul, w689330, Matrix.map_apply]
  by_cases h : H.L.c k a a = 0
  · rw [h, Int.cast_zero, mul_zero]
  · exact absurd (by have := congrFun (H.w779923 k a a h); funext t; have := congrFun (H.w779923 k a a h) t; simp only [Pi.add_apply] at this; simp only [Pi.zero_apply]; omega) hk

theorem w022583 {J : Ideal O} {v : w295602 n O} (h : w215794 J v) (A : w427199 n O) : w215794 J (A *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h k)

theorem w185256 {J : Ideal O} {v : w295602 n O} (h : w215794 J v) : w999952 J (ad H.L O v) := fun i j => by
  rw [w637531]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h k)

theorem w901187 {J : Ideal O} {M : w427199 n O} (h : w999952 J M) : M.trace ∈ J :=
  Ideal.sum_mem _ fun a _ => h a a

theorem w652637 (γ : w161820 H O) {J J' : Ideal O} {Y : w427199 n O} (hY : w999952 J Y)
    (hd : ∀ j, w999952 J' (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y))) :
    ∃ w : w295602 n O, w215794 J w ∧ w999952 J' (Y - ad H.L O w) := by
  have w557112 : IsUnit (w581521.w825663 H.L O).det := γ.w825663
  set v : w295602 n O := fun j => (ad H.L O (Pi.single j 1) * Y).trace
  set y := (w581521.w825663 H.L O)⁻¹ *ᵥ v
  have hy : w581521.w825663 H.L O *ᵥ y = v := by rw [mulVec_mulVec, mul_nonsing_inv _ w557112, one_mulVec]
  have w087302 : w215794 J v := fun j => w901187 (w521075 hY)
  refine ⟨y, w022583 w087302 _, ?_⟩
  have h1 : ∀ w, (ad H.L O w * (Y - ad H.L O y)).trace = 0 := fun w => by
    rw [mul_sub, trace_sub, ← w891079, hy, w819044, Finset.sum_mul, trace_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  set D := Y - ad H.L O y
  intro a i
  have hcol : w215794 J' (w581521.w825663 H.L O *ᵥ (D *ᵥ Pi.single i 1)) := fun j => by
    have key : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D)).trace = 0 := by
      have := h1 (ad H.L O (Pi.single i 1) *ᵥ Pi.single j 1)
      rw [w343292] at this
      have e1 : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1))).trace =
          (ad H.L O (Pi.single i 1) * ad H.L O (Pi.single j 1) * D).trace := by
        rw [← mul_assoc, trace_mul_comm, ← mul_assoc]
      rw [mul_sub, trace_sub, e1, ← mul_assoc, ← trace_sub, ← sub_mul]
      exact this
    have e2 : ad H.L O (D *ᵥ Pi.single i 1) = (ad H.L O (Y *ᵥ Pi.single i 1) - (Y * ad H.L O (Pi.single i 1) -
        ad H.L O (Pi.single i 1) * Y)) + (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D) := by
      simp only [D, sub_mulVec, w550753, w343292]; noncomm_ring
    rw [← single_one_dotProduct j (_ *ᵥ _), w891079, e2, mul_add, trace_add, key, add_zero]
    exact w901187 (w521075 (hd i))
  have : D *ᵥ Pi.single i 1 = (w581521.w825663 H.L O)⁻¹ *ᵥ (w581521.w825663 H.L O *ᵥ (D *ᵥ Pi.single i 1)) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ w557112, one_mulVec]
  have h2 := w022583 hcol (w581521.w825663 H.L O)⁻¹ a
  rw [← this, mulVec_single_one] at h2
  exact h2
end w680269

section w382845
open w581521.L w581521.w476069.w886635
variable (H : w555103 n l) (Λ : v574918 l)

open Classical in
def w926264 : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0 ∧ H.wt i ∈ Λ).toList

theorem w330887 (i : Fin n) : i ∈ w926264 H Λ ↔ H.wt i ≠ 0 ∧ H.wt i ∈ Λ := by
  classical
  simp [w926264]

variable (u₀ : Fin l → Oˣ) (g : w427199 n O) (op : Fin n → Fin n)
def w521310 (a : Fin n → O) : w427199 n O :=
  w201923 H (Ring.inverse 2) (w926264 H Λ) a * g * w201923 H (Ring.inverse 2) (w926264 H Λ).reverse (-a)
def w621265 (M : w427199 n O) (i : Fin n) : O :=
  Ring.inverse (w581521.w825663 H.L O i (op i)) * ((w150603 H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace
open Classical in
def w879480 (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 ∧ H.wt i ∈ Λ then
    a i - Ring.inverse (((v157470 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * w621265 H u₀ op (w521310 H Λ g a) i else 0

variable {H Λ u₀ g op} {I : Ideal O}

theorem w325874 (L : List (Fin n)) (a b : Fin n → O) :
    (L.map fun j => ((-a) j - (-b) j) • ad H.L O (Pi.single j 1)).sum = -(L.map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.sum_cons, ih, Pi.neg_apply, neg_add]
    congr 1
    rw [← neg_smul]; congr 1; ring

theorem w685852 (u : Fin l → Oˣ) : w150603 H u⁻¹ * w150603 H u = 1 := by
  rw [w119666, inv_mul_cancel, w241829]

theorem w628534 (hg : w999952 I (g - w150603 H u₀)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) :
    w999952 I (w521310 H Λ g a - w150603 H u₀) := by
  set k := w201923 H (Ring.inverse 2) (w926264 H Λ) a
  set k' := w201923 H (Ring.inverse 2) (w926264 H Λ).reverse (-a)
  have h1 : w999952 I (k - 1) := w854068 _ ha
  have h2 : w999952 I (k' - 1) := w854068 _ fun i => neg_mem (ha i)
  rw [w521310, show k * g * k' - w150603 H u₀ = (k - 1) * g * k' + (g - w150603 H u₀) * k' + w150603 H u₀ * (k' - 1) by noncomm_ring]
  exact w541159 (w541159 (w393364 (w393364 h1)) (w393364 hg)) (w521075 h2)

theorem w623414 (hg : w999952 I (g - w150603 H u₀)) {m : ℕ} {a b : Fin n → O} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) :
    w999952 (I ^ (m + 1)) (w521310 H Λ g a - w521310 H Λ g b - (((w926264 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * w150603 H u₀ -
      w150603 H u₀ * ((w926264 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum)) := by
  set S := ((w926264 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum
  set w488808 := w201923 H (Ring.inverse 2) (w926264 H Λ) a
  set w091031 := w201923 H (Ring.inverse 2) (w926264 H Λ) b
  set ka' := w201923 H (Ring.inverse 2) (w926264 H Λ).reverse (-a)
  set kb' := w201923 H (Ring.inverse 2) (w926264 H Λ).reverse (-b)
  set t₀ := w150603 H u₀
  have hS : w999952 (I ^ m) S := w052423 fun M hM => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
    exact w463354 (hab j) _
  have d1 : w999952 (I ^ (m + 1)) (w488808 - w091031 - S) := w039214 _ ha hb hab
  have d2 : w999952 (I ^ (m + 1)) (ka' - kb' - -S) := by
    have := w039214 (h2 := Ring.inverse 2) (H := H) (w926264 H Λ).reverse (a := -a) (b := -b) (fun i => neg_mem (ha i))
      (fun i => neg_mem (hb i)) (fun i => by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]; rw [← neg_sub]; exact neg_mem (hab i))
    rwa [w325874, List.map_reverse, List.sum_reverse] at this
  have hD : w999952 (I ^ m) (ka' - kb') := by
    rw [show ka' - kb' = (ka' - kb' - -S) + -S by abel]
    exact w541159 (w937154 (Ideal.pow_le_pow_right m.le_succ) d2) (by
      rw [← zero_sub]; exact w796159 w299079 hS)
  have w929847 : w999952 I (ka' - 1) := w854068 _ fun i => neg_mem (ha i)
  have w777486 : w999952 I (w091031 - 1) := w854068 _ hb
  rw [w521310, w521310]
  rw [show w488808 * g * ka' - w091031 * g * kb' - (S * t₀ - t₀ * S) = (w488808 - w091031 - S) * g * ka' + S * (g - t₀) * ka' +
      S * t₀ * (ka' - 1) + (w091031 - 1) * g * (ka' - kb') + (g - t₀) * (ka' - kb') + t₀ * (ka' - kb' - -S) by noncomm_ring]
  refine w541159 (w541159 (w541159 (w541159 (w541159 ?_ ?_) ?_) ?_) ?_) (w521075 d2)
  · exact w393364 (w393364 d1)
  · rw [pow_succ]; exact w393364 (w818288 hS hg)
  · rw [pow_succ]; exact w818288 (w393364 hS) w929847
  · rw [pow_succ']; exact w818288 (w393364 w777486) hD
  · rw [pow_succ']; exact w818288 hg hD

theorem w099862 {i j : Fin n} (hi : H.wt i ≠ 0) (h : H.wt j + H.wt (op i) = 0) (w825371 : H.wt i + H.wt (op i) = 0) : j = i :=
  H.one j i (by rw [eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left w825371]) (by
    rw [eq_neg_of_add_eq_zero_left h, ← eq_neg_of_add_eq_zero_left w825371]; exact hi)

theorem w040861 (w825371 : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n}
    (d : Fin n → O) (w935669 : i ∈ w926264 H Λ) :
    ((w150603 H u₀⁻¹ * (((w926264 H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum * w150603 H u₀ -
      w150603 H u₀ * ((w926264 H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum)) * ad H.L O (Pi.single (op i) 1)).trace =
      d i * ((((v157470 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * w581521.w825663 H.L O i (op i)) := by
  classical
  have w802658 : H.wt i ≠ 0 := ((w330887 H Λ i).1 w935669).1
  have e1 : ∀ j, w150603 H u₀⁻¹ * (ad H.L O (Pi.single j 1) * w150603 H u₀) = ((v157470 u₀⁻¹ (H.wt j) : Oˣ) : O) • ad H.L O (Pi.single j 1) := by
    intro j
    rw [← mul_assoc, w537533, smul_mul_assoc, mul_assoc, w685852, mul_one]
  have e2 : ∀ j, ((w150603 H u₀⁻¹ * (ad H.L O (Pi.single j 1) * w150603 H u₀ - w150603 H u₀ * ad H.L O (Pi.single j 1))) *
      ad H.L O (Pi.single (op i) 1)).trace = (((v157470 u₀⁻¹ (H.wt j) : Oˣ) : O) - 1) * w581521.w825663 H.L O j (op i) := by
    intro j
    rw [mul_sub, e1, ← mul_assoc, w685852, one_mul, sub_mul, trace_sub, smul_mul_assoc, trace_smul, w514583,
      smul_eq_mul]
    ring
  simp only [w926264, Finset.sum_map_toList]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, trace_sum]
  rw [Finset.sum_eq_single i]
  · rw [show d i • ad H.L O (Pi.single i 1) * w150603 H u₀ - w150603 H u₀ * (d i • ad H.L O (Pi.single i 1)) =
      d i • (ad H.L O (Pi.single i 1) * w150603 H u₀ - w150603 H u₀ * ad H.L O (Pi.single i 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul]
  · intro j _ hj
    rw [show d j • ad H.L O (Pi.single j 1) * w150603 H u₀ - w150603 H u₀ * (d j • ad H.L O (Pi.single j 1)) =
      d j • (ad H.L O (Pi.single j 1) * w150603 H u₀ - w150603 H u₀ * ad H.L O (Pi.single j 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul,
      w727334 (fun h => hj (w099862 w802658 h (w825371 i))), mul_zero, mul_zero]
  · intro h; exact absurd (by simpa using (w330887 H Λ i).1 w935669) h
end w382845

section w364434
open w581521.L w581521.w476069.w886635
variable {H : w555103 n l} {Λ : v574918 l} {u₀ : Fin l → Oˣ} {g : w427199 n O} {op : Fin n → Fin n} {I : Ideal O}

theorem w458803 [IsAdicComplete I O] (w825371 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (w581521.w825663 H.L O i (op i)))
    (hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((v157470 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1))
    (hg : w999952 I (g - w150603 H u₀)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ ∀ i ∈ w926264 H Λ,
      ((w150603 H u₀⁻¹ * w521310 H Λ g L - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0 := by
  classical
  have hz : ∀ M : w427199 n O, w150603 H u₀⁻¹ * M - 1 = w150603 H u₀⁻¹ * (M - w150603 H u₀) := fun M => by rw [mul_sub, w685852]
  have w669937 : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, w879480 H Λ u₀ g op a i ∈ I := by
    intro a ha i
    simp only [w879480]
    split_ifs with hi
    · refine I.sub_mem (ha i) (I.mul_mem_left _ (I.mul_mem_left _ ?_))
      rw [hz]
      exact w901187 (w393364 (w521075 (w628534 hg ha)))
    · exact I.zero_mem
  have w568790 : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, w879480 H Λ u₀ g op a i - w879480 H Λ u₀ g op b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [w879480]
    split_ifs with hi
    · have hR := w623414 (Λ := Λ) hg ha hb hab
      have w745081 := w040861 (Λ := Λ) (u₀ := u₀) w825371 (fun j => a j - b j) ((w330887 H Λ i).2 hi)
      beta_reduce at w745081
      have hr := w901187 (w393364 (N := ad H.L O (Pi.single (op i) 1)) (w521075 (M := w150603 H u₀⁻¹) hR))
      set χ := ((v157470 u₀⁻¹ (H.wt i) : Oˣ) : O)
      set κ := w581521.w825663 H.L O i (op i)
      have key : w621265 H u₀ op (w521310 H Λ g a) i - w621265 H u₀ op (w521310 H Λ g b) i = Ring.inverse κ *
          (((w150603 H u₀⁻¹ * (w521310 H Λ g a - w521310 H Λ g b - (((w926264 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * w150603 H u₀ -
            w150603 H u₀ * ((w926264 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
            (a i - b i) * ((χ - 1) * κ)) := by
        rw [← w745081]
        simp only [w621265, mul_sub, sub_mul, trace_sub]
        ring
      have e : a i - Ring.inverse (χ - 1) * w621265 H u₀ op (w521310 H Λ g a) i -
          (b i - Ring.inverse (χ - 1) * w621265 H u₀ op (w521310 H Λ g b) i) =
          -(Ring.inverse (χ - 1) * Ring.inverse κ) * ((w150603 H u₀⁻¹ * (w521310 H Λ g a - w521310 H Λ g b -
            (((w926264 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * w150603 H u₀ -
            w150603 H u₀ * ((w926264 H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
          (a i - b i) * (1 - (Ring.inverse (χ - 1) * (χ - 1)) * (Ring.inverse κ * κ)) := by
        linear_combination (-Ring.inverse (χ - 1)) * key
      rw [e, Ring.inverse_mul_cancel _ (hχ i hi.1 hi.2), Ring.inverse_mul_cancel _ (hκ i hi.1), mul_one, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hr
    · simp
  obtain ⟨L, hL, hfix⟩ := w333262 I (w879480 H Λ u₀ g op) w669937 w568790
  refine ⟨L, hL, fun i hi => ?_⟩
  have hi' := (w330887 H Λ i).1 hi
  have h0 := congrFun hfix i
  simp only [w879480, hi', ne_eq, not_false_eq_true, and_self, if_true, sub_eq_self] at h0
  have h1 : w621265 H u₀ op (w521310 H Λ g L) i = 0 := by
    have := congrArg ((((v157470 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * ·) h0
    simpa only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hχ i hi'.1 hi'.2), one_mul] using this
  have h2 := congrArg (w581521.w825663 H.L O i (op i) * ·) h1
  simpa only [w621265, mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi'.1), one_mul] using h2
end w364434

section w808238
open w581521.L w581521.w476069.w886635
variable {H : w555103 n l} {Λ : v574918 l} {I : Ideal O}

theorem w975351 (σ : Std H) : ∃ w317680 : Fin n → Fin l → ℤ, ∀ j, H.wt j = 0 → ∀ a, H.L.c j a a = H.wt a ⬝ᵥ w317680 j := by
  choose b hb using σ.base.1
  refine ⟨fun j k => H.L.c j (b k) (b k), fun j hj a => ?_⟩
  obtain ⟨t, ht⟩ := σ.v957874 (y := (Pi.single j 1 : w295602 n ℝ)) (fun i hi => by
    rw [Pi.single_apply, if_neg (fun e : i = j => hi (by rw [e]; exact hj))])
  have hd : ∀ a, ((H.L.c j a a : ℤ) : ℝ) = ∑ k, (H.wt a k : ℝ) * t k := fun a => by
    have := congrFun (congrFun ht a) a
    rw [w689330, Matrix.map_apply] at this
    rw [this]; simp [v201174, dotProduct]
  have w256465 : ∀ k, t k = ((H.L.c j (b k) (b k) : ℤ) : ℝ) := fun k => by
    rw [hd, hb]; simp [Pi.single_apply]
  apply Int.cast_injective (α := ℝ)
  rw [hd]; simp [dotProduct, w256465]

theorem w747415 {J : Ideal O} {τ : O} (hτ : τ ∈ J) (v : Oˣ) (w573381 : (v : O) = 1 + τ) (z : ℤ) :
    ((v ^ z : Oˣ) : O) - (1 + (z : O) * τ) ∈ J * J := by
  have hB : ((v⁻¹ : Oˣ) : O) * (1 + τ) = 1 := by rw [← w573381, Units.inv_mul]
  have w347809 : ((v⁻¹ : Oˣ) : O) - (1 - τ) = ((v⁻¹ : Oˣ) : O) * (τ * τ) := by linear_combination (1 - τ) * hB
  have w632879 : τ * τ ∈ J * J := Ideal.mul_mem_mul hτ hτ
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, Units.val_mul, w573381]
    convert_to (((v ^ (k : ℤ) : Oˣ) : O) - (1 + ((k : ℤ) : O) * τ)) * (1 + τ) + ((k : ℤ) : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    exact add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ w632879)
  | pred k ih =>
    rw [_root_.zpow_sub_one, Units.val_mul]
    convert_to (((v ^ (-(k : ℤ)) : Oˣ) : O) - (1 + ((-(k : ℤ) : ℤ) : O) * τ)) * ((v⁻¹ : Oˣ) : O) +
      (1 - (k : O) * τ) * (((v⁻¹ : Oˣ) : O) - (1 - τ)) + (k : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    rw [w347809]
    exact add_mem (add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ w632879)))
      (Ideal.mul_mem_left _ _ w632879)

theorem w512255 {J : Ideal O} {τ : Fin l → O} (hτ : ∀ k, τ k ∈ J) (v : Fin l → Oˣ) (w573381 : ∀ k, (v k : O) = 1 + τ k)
    (z : Fin l → ℤ) : ((v157470 v z : Oˣ) : O) - (1 + ∑ k, (z k : O) * τ k) ∈ J * J := by
  classical
  have : ∀ s : Finset (Fin l), ((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k) ∈ J * J := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, Units.val_mul]
      have hb : ∑ k ∈ s, (z k : O) * τ k ∈ J := Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hτ k)
      convert_to (((v k ^ z k : Oˣ) : O) - (1 + (z k : O) * τ k)) * ((∏ k ∈ s, v k ^ z k : Oˣ) : O) +
        (1 + (z k : O) * τ k) * (((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k)) +
        ((z k : O) * τ k) * (∑ k ∈ s, (z k : O) * τ k) ∈ J * J using 1
      · ring
      exact add_mem (add_mem (Ideal.mul_mem_right _ _ (w747415 (hτ k) (v k) (w573381 k) (z k))) (Ideal.mul_mem_left _ _ ih))
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (hτ k)) hb)
  exact this Finset.univ

theorem w655888 (v : Fin l → Oˣ) : w150603 H v - 1 = diagonal fun a => ((v157470 v (H.wt a) : Oˣ) : O) - 1 := by
  rw [w150603, ← diagonal_one, diagonal_sub]

theorem w692035 {op : Fin n → Fin n} (w825371 : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n} (hi : H.wt i ≠ 0) (w : w295602 n O) :
    (ad H.L O w * ad H.L O (Pi.single (op i) 1)).trace = w i * w581521.w825663 H.L O i (op i) := by
  classical
  rw [w819044, Finset.sum_mul, trace_sum, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, trace_smul, w514583, smul_eq_mul]
  · intro j _ hj
    rw [smul_mul_assoc, trace_smul, w514583, w727334 (fun h => hj (w099862 hi h (w825371 i))), smul_zero]
  · simp

theorem w073432 [IsAdicComplete I O] (γ : w112899 H O) {op : Fin n → Fin n} (w825371 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (w581521.w825663 H.L O i (op i))) {u₀ : Fin l → Oˣ} {M : w427199 n O}
    (hM : M ∈ G H Λ (⊤ : Subring O))
    (w592256 : ∀ i ∈ w926264 H Λ, ((w150603 H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0)
    {m : ℕ} {u₁ : Fin l → Oˣ} (h1 : w999952 I (w150603 H u₁ - w150603 H u₀)) (h2 : w999952 (I ^ (m + 1)) (M - w150603 H u₁)) :
    ∃ w188269 : Fin l → Oˣ, w999952 I (w150603 H w188269 - w150603 H u₀) ∧ w999952 (I ^ (m + 1 + 1)) (M - w150603 H w188269) := by
  classical
  set J := I ^ (m + 1) with w513829
  have hJI : J ≤ I := Ideal.pow_le_self (Nat.succ_ne_zero m)
  have w303204 : J * J ≤ I ^ (m + 1 + 1) := by rw [w513829, ← pow_add]; exact Ideal.pow_le_pow_right (by omega)
  set N := w150603 H u₁⁻¹ * M with hN
  set Y := N - 1 with w850221
  have hMN : M = w150603 H u₁ * N := by rw [hN, ← mul_assoc, w798973, one_mul]
  have w381300 : N = 1 + Y := by rw [w850221]; abel
  have w729139 : N ∈ G H Λ (⊤ : Subring O) := mul_mem (w202949 (w954821 _)) hM
  have hY : w999952 J Y := by
    rw [show Y = w150603 H u₁⁻¹ * (M - w150603 H u₁) by rw [w850221, hN, mul_sub, w685852]]
    exact w521075 h2
  have w403411 : w954675 H.L N := w165530 γ.tow161820 w729139
  have hd : ∀ j, w999952 (J * J) (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y)) := by
    intro j
    have hN1 := w403411 (Pi.single j 1)
    rw [w381300, add_mulVec, one_mulVec, w512220] at hN1
    rw [show ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y) =
      -((1 + Y) * ad H.L O (Pi.single j 1) - (ad H.L O (Pi.single j 1) + ad H.L O (Y *ᵥ Pi.single j 1)) * (1 + Y)) -
        ad H.L O (Y *ᵥ Pi.single j 1) * Y by noncomm_ring, hN1, sub_self, neg_zero, zero_sub, ← zero_sub]
    exact w796159 w299079 (w818288 (w185256 (w730868 hY _)) hY)
  obtain ⟨w, hw, w638798⟩ := w652637 γ.tow161820 hY hd
  have w274304 : w999952 (I ^ (m + 1 + 1)) (Y - ad H.L O w) := w937154 w303204 w638798
  have w110546 : w999952 I (w150603 H (u₀⁻¹ * u₁) - 1) := by
    rw [show w150603 H (u₀⁻¹ * u₁) - 1 = w150603 H u₀⁻¹ * (w150603 H u₁ - w150603 H u₀) by rw [mul_sub, w685852, w119666]]
    exact w521075 h1
  have hwr : ∀ i, H.wt i ≠ 0 → w i ∈ I ^ (m + 1 + 1) := by
    intro i hi
    have w424072 : H.wt (op i) ≠ 0 := fun e => hi (by simpa [e] using w825371 i)
    by_cases hΛ : H.wt i ∈ Λ
    · have h0 := w592256 i ((w330887 H Λ i).2 ⟨hi, hΛ⟩)
      set E := ad H.L O (Pi.single (op i) 1)
      have e1 : w150603 H u₀⁻¹ * M - 1 = (w150603 H (u₀⁻¹ * u₁) - 1) + (w150603 H (u₀⁻¹ * u₁) - 1) * Y + (Y - ad H.L O w) + ad H.L O w := by
        rw [hMN, w381300, ← w119666]; noncomm_ring
      rw [e1, add_mul, add_mul, add_mul, trace_add, trace_add, trace_add, w692035 w825371 hi] at h0
      rw [w655888 (H := H) (u₀⁻¹ * u₁), w961532 w424072, zero_add] at h0
      rw [← w655888 (H := H) (u₀⁻¹ * u₁)] at h0
      have hx : w i * w581521.w825663 H.L O i (op i) ∈ I ^ (m + 1 + 1) := by
        rw [show w i * w581521.w825663 H.L O i (op i) = -(((w150603 H (u₀⁻¹ * u₁) - 1) * Y * E).trace + ((Y - ad H.L O w) * E).trace) by
          linear_combination h0]
        refine neg_mem (add_mem ?_ (w901187 (w393364 w274304)))
        rw [show m + 1 + 1 = 1 + (m + 1) by omega, pow_add, pow_one]
        exact w901187 (w393364 (w818288 w110546 hY))
      rw [show w i = w i * w581521.w825663 H.L O i (op i) * Ring.inverse (w581521.w825663 H.L O i (op i)) by
        rw [mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi), mul_one]]
      exact Ideal.mul_mem_right _ _ hx
    · obtain ⟨mm, ν, cr⟩ := γ.w739279.w255345 hi (w825371 i)
      obtain ⟨a, ha⟩ := mid cr
      have hwa : H.wt a = H.wt i + H.wt (op i) := H.w779923 i (op i) a ha
      have w800729 : Y ∈ w681938 H O Λ := sub_mem (w433694 w729139) (by rw [← diagonal_one]; exact w361759 (zero_mem Λ) _)
      have w817816 : Y a (op i) = 0 := w800729 a (op i) (by rw [hwa, add_sub_cancel_right]; exact hΛ)
      have w476970 : ad H.L O w a (op i) = w i * (H.L.c i a (op i) : O) := by
        rw [w637531, Finset.sum_eq_single i]
        · intro k _ hk
          have : H.L.c k a (op i) = 0 := by
            by_contra hc
            have e := H.w779923 k (op i) a hc
            rw [hwa] at e
            exact hk (H.one k i (add_right_cancel e).symm (by rw [(add_right_cancel e).symm]; exact hi))
          rw [this, Int.cast_zero, mul_zero]
        · simp
      have hx := w274304 a (op i)
      rw [Matrix.sub_apply, w817816, w476970, zero_sub] at hx
      have hu := γ.str i a (op i) ha
      rw [show w i = -(-(w i * (H.L.c i a (op i) : O))) * Ring.inverse ((H.L.c i a (op i) : ℤ) : O) by
        rw [neg_neg, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]]
      exact Ideal.mul_mem_right _ _ (neg_mem hx)
  obtain ⟨w317680, w285409⟩ := w975351 γ.w739279
  set w132972 : w295602 n O := fun j => if H.wt j = 0 then w j else 0 with w291673
  have w611153 : w215794 J w132972 := fun j => by
    simp only [w291673]; split_ifs
    · exact hw j
    · exact J.zero_mem
  have w979147 : w215794 (I ^ (m + 1 + 1)) (w - w132972) := fun j => by
    simp only [w291673, Pi.sub_apply]; split_ifs with hj
    · rw [sub_self]; exact zero_mem _
    · rw [sub_zero]; exact hwr j hj
  set τ : Fin l → O := fun k => ∑ j, w132972 j * (w317680 j k : O) with w357142
  have hτ : ∀ k, τ k ∈ J := fun k => Ideal.sum_mem _ fun j _ => J.mul_mem_right _ (w611153 j)
  have w437290 : ad H.L O w132972 = diagonal fun a => ∑ k, (H.wt a k : O) * τ k := by
    ext a b
    rw [w637531, diagonal_apply]
    split_ifs with hab
    · subst hab
      have : ∀ j, w132972 j * (H.L.c j a a : O) = ∑ k, (H.wt a k : O) * (w132972 j * (w317680 j k : O)) := fun j => by
        by_cases hj : H.wt j = 0
        · rw [w285409 j hj a]; simp only [dotProduct]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        · simp [w291673, hj]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
      simp only [w357142, Finset.mul_sum]
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : H.wt j = 0
      · rw [w881886 hj hab, Int.cast_zero, mul_zero]
      · simp [w291673, hj]
  have w083319 : I ≤ (⊥ : Ideal O).jacobson := IsAdicComplete.le_jacobson_bot I
  let v : Fin l → Oˣ := fun k => (Ideal.mem_jacobson_bot.1 (w083319 (hJI (hτ k))) 1).unit
  have w573381 : ∀ k, (v k : O) = 1 + τ k := fun k => by simp [v, add_comm]
  have w710418 : w999952 (J * J) (w150603 H v - (1 + ad H.L O w132972)) := by
    rw [w437290, ← diagonal_one, diagonal_add, w150603, diagonal_sub]
    intro a b
    rw [diagonal_apply]
    split_ifs with hab
    · exact w512255 hτ v w573381 (H.wt a)
    · exact (J * J).zero_mem
  refine ⟨u₁ * v, ?_, ?_⟩
  · rw [← w119666, show w150603 H u₁ * w150603 H v - w150603 H u₀ = w150603 H u₁ * ((w150603 H v - (1 + ad H.L O w132972)) + ad H.L O w132972) + (w150603 H u₁ - w150603 H u₀) by
      noncomm_ring]
    exact w541159 (w521075 (w541159 (w937154 (le_trans Ideal.mul_le_right hJI) w710418)
      (w937154 hJI (w185256 w611153)))) h1
  · rw [← w119666, hMN, w381300]
    rw [show w150603 H u₁ * (1 + Y) - w150603 H u₁ * w150603 H v = w150603 H u₁ * ((Y - ad H.L O w) + ad H.L O (w - w132972) - (w150603 H v - (1 + ad H.L O w132972))) by
      rw [w550753]; noncomm_ring]
    exact w521075 (w796159 (w541159 w274304 (w185256 w979147)) (w937154 w303204 w710418))
end w808238

section w843646
open w581521.L w581521.w476069.w886635
variable {H : w555103 n l} {Λ : v574918 l} {I : Ideal O}

theorem w801516 [IsAdicComplete I O] (γ : w112899 H O) {op : Fin n → Fin n} (w825371 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (w581521.w825663 H.L O i (op i))) (t₀ : w427199 n O) (ht₀ : t₀ ∈ T H (⊤ : Subring O))
    (hreg : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) (g : w427199 n O) (w839725 : g ∈ G H Λ (⊤ : Subring O))
    (hcg : w095252 I g t₀) : ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), w095252 I k 1 ∧ k * g = t * k := by
  classical
  obtain ⟨u₀, -, rfl⟩ := w468405.1 ht₀
  have hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((v157470 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) := by
    intro i hi hΛ
    have h := hreg i hi hΛ
    simp only [w150603, diagonal_apply_eq] at h
    have e : ((v157470 u₀⁻¹ (H.wt i) : Oˣ) : O) * ((v157470 u₀ (H.wt i) : Oˣ) : O) = 1 := by
      rw [← Units.val_mul, ← w256484, inv_mul_cancel]; simp [v157470]
    rw [show ((v157470 u₀⁻¹ (H.wt i) : Oˣ) : O) - 1 = -(((v157470 u₀⁻¹ (H.wt i) : Oˣ) : O) * (((v157470 u₀ (H.wt i) : Oˣ) : O) - 1)) by
      linear_combination e]
    exact ((Units.isUnit _).mul h).neg
  have hg : w999952 I (g - w150603 H u₀) := hcg
  obtain ⟨L, hL, w592256⟩ := w458803 (Λ := Λ) w825371 hκ hχ hg
  have hsL : ∀ i ∈ w926264 H Λ, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => (w330887 H Λ i).1 hi
  have w845697 : ∀ i ∈ (w926264 H Λ).reverse, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => hsL i (List.mem_reverse.1 hi)
  set k := w201923 H (Ring.inverse 2) (w926264 H Λ) L
  set k' := w201923 H (Ring.inverse 2) (w926264 H Λ).reverse (-L)
  have w058584 : k * k' = 1 := w157773 γ.tow161820 _ (fun i hi => (hsL i hi).1) L
  have w168132 : k' * k = 1 := by
    have := w157773 γ.tow161820 (w926264 H Λ).reverse (fun i hi => (w845697 i hi).1) (-L)
    rwa [List.reverse_reverse, neg_neg] at this
  have hM : w521310 H Λ g L ∈ G H Λ (⊤ : Subring O) := mul_mem (mul_mem (w258442 _ hsL L) w839725) (w258442 _ w845697 (-L))
  have w920414 : ∀ m : ℕ, ∃ u₁ : Fin l → Oˣ, w999952 I (w150603 H u₁ - w150603 H u₀) ∧ w999952 (I ^ (m + 1)) (w521310 H Λ g L - w150603 H u₁) := by
    intro m
    induction m with
    | zero => exact ⟨u₀, by rw [sub_self]; exact w299079, by rw [zero_add, pow_one]; exact w628534 hg hL⟩
    | succ m ih =>
      obtain ⟨u₁, h1, h2⟩ := ih
      exact w073432 γ w825371 hκ hM w592256 h1 h2
  have w245098 : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hoff : ∀ a b, a ≠ b → w521310 H Λ g L a b = 0 := by
    intro a b hab
    refine IsHausdorff.haus' (I := I) _ fun m => (w245098 _ _ _).2 ?_
    obtain ⟨u₁, -, h2⟩ := w920414 m
    have := h2 a b
    rw [Matrix.sub_apply, w150603, diagonal_apply_ne _ hab, sub_zero] at this
    rw [sub_zero]
    exact Ideal.pow_le_pow_right m.le_succ this
  have w588167 : w521310 H Λ g L = diagonal fun a => w521310 H Λ g L a a := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [diagonal_apply_ne _ hab, hoff a b hab]
  obtain ⟨M', -, hMM'⟩ := w086024 γ.tow161820 hM
  have w800729 : w521310 H Λ g L ∈ w681938 H O {0} := by rw [w588167]; exact w361759 (Set.mem_singleton 0) _
  have w463283 : w521310 H Λ g L ∈ T H (⊤ : Subring O) := γ.tor (w165530 γ.tow161820 hM) hMM' w800729 fun _ => Subring.mem_top _
  refine ⟨k, w258442 _ hsL L, _, w463283, fun i j => w854068 _ hL i j, ?_⟩
  rw [w521310, mul_assoc, w168132, mul_one]
end w843646

open w581521.L w581521.w476069.w886635 in
theorem w239294 : w672629 := by
  intro n l H σ
  obtain ⟨c₀, hc₀⟩ := w321958 σ
  choose op w825371 w942730 using σ.w224517
  have w759933 : ∀ i, w581521.w825663 H.L ℤ i (op i) ≠ 0 := fun i h => w942730 i (by
    have : w581521.w825663 H.L ℝ i (op i) = ((w581521.w825663 H.L ℤ i (op i) : ℤ) : ℝ) := by simp [w581521.w825663]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, hc1⟩ := Finite.exists_le fun i : Fin n => (w581521.w825663 H.L ℤ i (op i)).natAbs
  refine ⟨c₀ + c1 + 2, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : w112899 H O := hc₀ _ (by omega) O hu
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (w581521.w825663 H.L O i (op i)) := fun i _ => by
    have : w581521.w825663 H.L O i (op i) = ((w581521.w825663 H.L ℤ i (op i) : ℤ) : O) := by simp [w581521.w825663]
    rw [this]
    exact w841299 hu (w759933 i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => w801516 γ w825371 hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact w321206 I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy

end w581521.w476069
