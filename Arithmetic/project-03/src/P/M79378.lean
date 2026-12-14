module
public import P.M24046
public import P.M61261
public import P.M09900

@[expose] public section

noncomputable section

open w563048.V w655421 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w439130.w250134

universe u

variable {Ω : Type u} {B : Type} [CommRing B] {k K : Ω → Type} [∀ o, Field (k o)] [∀ o, IsAlgClosed (k o)]
  [∀ o, Field (K o)] [∀ o, Algebra (k o) (K o)] [∀ o, w523590 (k o) (K o)] {σ : v088177}

namespace v088177

section Defs

variable (σ) (ev : ∀ o, B →+* k o) (ξ υ : ∀ o, K o) (G : σ.Γ → B[X][Y])

def w983577 (N : σ.w380327 → B[X][Y]) : Prop :=
  ∀ o, σ.v420879 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) fun s => (N s).map (mapRingHom (ev o))

abbrev w487675 (o : Ω) (w : ℕ) (u : B[X][Y]) : K o :=
  σ.w777204 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) w (u.map (mapRingHom (ev o)))

def w086522 (w : ℕ) (u : B[X][Y]) : Prop :=
  w856334 (w * σ.w095456 ^ 2) u ∧ ∀ o, σ.w487675 ev ξ υ G o w u ∈ w943667 (k o) (ξ o) w

end Defs

variable [∀ o, CharZero (k o)] {ev : ∀ o, B →+* k o} {ξ υ : ∀ o, K o} {G : σ.Γ → B[X][Y]} {N : σ.w380327 → B[X][Y]}

private def w906691 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.w380327 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (N (σ.s c 0) ^ (σ.w095456 + 2) * σ.w673880 G N c ^ σ.w095456) ^ w

private def w420692 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.w380327 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    R[X][Y] :=
  (σ.w779542 G N c * derivative (G σ.w827718) ^ (σ.w095456 - 1)) ^ w

private theorem w715238 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.w380327 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (w906691 G N c w).map (mapRingHom f) =
      w906691 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [w906691, Polynomial.map_pow, Polynomial.map_mul, w894855]

private theorem w793543 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.w380327 → R[X][Y]) (c : σ.Γ) (w : ℕ) :
    (w420692 G N c w).map (mapRingHom f) =
      w420692 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w := by
  simp only [w420692, Polynomial.map_pow, Polynomial.map_mul, w085392, Polynomial.derivative_map]

private theorem w283777 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.w380327 → R[X][Y])
    (c : σ.Γ) (w : ℕ) (u u' : R[X][Y]) : σ.v601116 G N c w u u' ↔
      G σ.w827718 ∣ u * w906691 G N c w - σ.w626054 N c (w * σ.w095456 ^ 2) u' * w420692 G N c w :=
  Iff.rfl

private def w868974 {R : Type} [CommRing R] (N : σ.w380327 → R[X][Y]) (c : σ.Γ) (d : ℕ) (r : R[X][Y]) :
    R[X][Y] →ₗ[R] R[X][Y] where
  toFun q := σ.w626054 N c d q * r
  map_add' q q' := by
    have := w074764 (S := R[X][Y]) Finset.univ d (fun _ : Fin 2 => (1 : R)) ![q, q']
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Fin.sum_univ_two, one_smul, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [w626054, this, add_mul]
  map_smul' b q := by
    have := w074764 (S := R[X][Y]) {()} d (fun _ => b) (fun _ => q)
      (N (σ.s c 0)) (N (σ.s c 1)) (N (σ.s c 2))
    simp only [Finset.sum_singleton] at this
    simp only [w626054, this, RingHom.id_apply, smul_mul_assoc]

private theorem w947978 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (N : σ.w380327 → R[X][Y])
    (c : σ.Γ) (d : ℕ) (r q : R[X][Y]) :
    (w868974 N c d r q).map (mapRingHom f) =
      w868974 (fun s => (N s).map (mapRingHom f)) c d (r.map (mapRingHom f)) (q.map (mapRingHom f)) := by
  change (σ.w626054 N c d q * r).map (mapRingHom f) =
    σ.w626054 (fun s => (N s).map (mapRingHom f)) c d (q.map (mapRingHom f)) * r.map (mapRingHom f)
  rw [Polynomial.map_mul, w328116]

private theorem w883736 {R : Type} [CommRing R] (N : σ.w380327 → R[X][Y]) (c : σ.Γ) (d : ℕ)
    (r q : R[X][Y]) : w868974 N c d r q = σ.w626054 N c d q * r :=
  rfl

private theorem w058200 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {G : σ.Γ → R[X][Y]}
    {N : σ.w380327 → R[X][Y]} {c : σ.Γ} {w : ℕ} {u u' : R[X][Y]} (hT : σ.v601116 G N c w u u') :
    σ.v601116 (fun c => (G c).map (mapRingHom f)) (fun s => (N s).map (mapRingHom f)) c w
      (u.map (mapRingHom f)) (u'.map (mapRingHom f)) := by
  rw [w283777] at hT ⊢
  have := Polynomial.map_dvd (mapRingHom f) hT
  rwa [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, w715238, w793543, ← w328116] at this

private abbrev w659671 {J : Type} (w : J → ℕ) (n : ℕ) : Type := Σ j, Bool × v126896 (w j * n ^ 2)

private def w800194 {R : Type} [CommRing R] {J : Type} {w : J → ℕ} {n : ℕ} (t : w659671 w n → R) (j : J)
    (b : Bool) : R[X][Y] :=
  w548488 fun q => t ⟨j, b, q⟩

private def w412864 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.w380327 → R[X][Y]) {J : Type} [DecidableEq J]
    (w : J → ℕ) (m : J → R[X][Y]) : Option J → w659671 w σ.w095456 → R[X][Y]
  | none, ⟨j, false, q⟩ => m j * monomial q.1.2.val (monomial q.1.1.val 1)
  | none, ⟨_, true, _⟩ => 0
  | some j, ⟨j', false, q⟩ =>
    if j' = j then monomial q.1.2.val (monomial q.1.1.val 1) * w906691 G N (σ.base 1) (w j') else 0
  | some j, ⟨j', true, q⟩ => if j' = j then
      -w868974 N (σ.base 1) (w j' * σ.w095456 ^ 2) (w420692 G N (σ.base 1) (w j'))
        (monomial q.1.2.val (monomial q.1.1.val 1)) else 0

private theorem w789296 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : σ.Γ → R[X][Y])
    (N : σ.w380327 → R[X][Y]) {J : Type} [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (e : Option J)
    (l : w659671 w σ.w095456) :
    (w412864 G N w m e l).map (mapRingHom f) = w412864 (fun c => (G c).map (mapRingHom f))
      (fun s => (N s).map (mapRingHom f)) w (fun j => (m j).map (mapRingHom f)) e l := by
  obtain ⟨j', b, q⟩ := l
  cases e <;> cases b <;> simp only [w412864] <;> (try split_ifs) <;>
    simp [w715238, w793543, w947978, Polynomial.map_mul, Polynomial.map_neg]

private theorem w330275 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.w380327 → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : w659671 w σ.w095456 → R) :
    ∑ l, t l • w412864 G N w m none l = ∑ j, m j * w800194 t j false := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_bool, w800194, w027930, Finset.mul_sum]
  simp [w412864]

private theorem w961966 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.w380327 → R[X][Y]) {J : Type}
    [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : w659671 w σ.w095456 → R) (j : J) :
    ∑ l, t l • w412864 G N w m (some j) l = w800194 t j false * w906691 G N (σ.base 1) (w j) -
      w868974 N (σ.base 1) (w j * σ.w095456 ^ 2) (w420692 G N (σ.base 1) (w j)) (w800194 t j true) := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · rw [Fintype.sum_prod_type, Fintype.sum_bool, w800194, w800194, w027930, w027930,
      map_sum, Finset.sum_mul]
    simp [w412864, Finset.sum_neg_distrib]
    abel
  · intro j' _ hj
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp [w412864, hj]
  · simp

private theorem w291325 {R : Type} [CommRing R] (G : σ.Γ → R[X][Y]) (N : σ.w380327 → R[X][Y])
    {J : Type} [Fintype J] [DecidableEq J] (w : J → ℕ) (m : J → R[X][Y]) (t : w659671 w σ.w095456 → R)
    (j : J) :
    σ.v601116 G N (σ.base 1) (w j) (w800194 t j false) (w800194 t j true) ↔
      G σ.w827718 ∣ ∑ l, t l • w412864 G N w m (some j) l := by
  rw [w961966, w283777, w883736]

section Field

variable {k₀ K₀ : Type} [Field k₀] [Field K₀] [Algebra k₀ K₀] {x y : K₀} {G₀ : σ.Γ → k₀[X][Y]}
  {N₀ : σ.w380327 → k₀[X][Y]}

private def w078326 (Q : v921748 k₀ K₀) (a : ℤ) : Submodule k₀ K₀ where
  carrier := {f | Q.1 f ≤ WithZero.exp a}
  add_mem' {f g} ha hb := show Q.1 (f + g) ≤ WithZero.exp a from Q.1.map_add_le ha hb
  zero_mem' := by simp
  smul_mem' c f hf := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · simpa [Algebra.smul_def, Q.2.2 c hc] using hf

private theorem w029075 {Q : v921748 k₀ K₀} {a : ℤ} {f : K₀} : f ∈ w078326 Q a ↔ Q.1 f ≤ WithZero.exp a :=
  Iff.rfl

private def w461816 {J : Type} {w : J → ℕ} {n : ℕ} (e : ∀ j, v126896 (w j * n ^ 2) → K₀) (j₀ : J) :
    (w659671 w n → k₀) →ₗ[k₀] K₀ :=
  ∑ q, (LinearMap.proj (R := k₀) (φ := fun _ : w659671 w n => k₀) ⟨j₀, false, q⟩).smulRight (e j₀ q)

private theorem w291941 {J : Type} {w : J → ℕ} (j₀ : J) (t : w659671 w σ.w095456 → k₀) :
    w461816 (fun j q => σ.w777204 x y G₀ (w j) (monomial q.1.2.val (monomial q.1.1.val 1))) j₀ t =
      σ.w777204 x y G₀ (w j₀) (w800194 t j₀ false) := by
  rw [w800194, w027930, w777204, w204041]
  simp [w461816]

private theorem w601362 {v : ℤᵐ⁰} {a : ℤ} (h1 : v ≤ WithZero.exp a) (h2 : ¬v ≤ WithZero.exp (a - 1)) :
    v = WithZero.exp a := by
  have w573381 : v ≠ 0 := by
    rintro rfl
    exact h2 zero_le
  rw [← WithZero.exp_log w573381] at h1 h2 ⊢
  rw [WithZero.exp_le_exp] at h1 h2
  congr 1
  omega

variable [IsAlgClosed k₀] [CharZero k₀] [w523590 k₀ K₀]

private theorem v420879.w067893 (h : σ.v420879 x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (hw : ∀ j, 0 < w j) (m : J → k₀[X][Y]) {s : J → K₀} (hs : ∀ j, s j ∈ w943667 k₀ x (w j)) :
    ∃ t : w659671 w σ.w095456 → k₀, (∀ j, σ.w777204 x y G₀ (w j) (w800194 t j false) = s j) ∧
      ∀ j, G₀ σ.w827718 ∣ ∑ l, t l • w412864 G₀ N₀ w m (some j) l := by
  have hp := h.w915059
  have hk := w223424 k₀ σ.w095456
  choose q₀ hq₀ e₀ using fun j => hp.w835323 hk σ.w827718 (hw j) (hs j)
  choose q₁ hq₁ e₁ using fun j => hp.w835323 hk (σ.base 1) (hw j) (hs j)
  let t : w659671 w σ.w095456 → k₀ := fun l =>
    w984790 (w l.1 * σ.w095456 ^ 2) (cond l.2.1 (q₁ l.1) (q₀ l.1)) l.2.2
  have t₀ : ∀ j, w800194 t j false = q₀ j := fun j => by
    change w548488 (w984790 (w j * σ.w095456 ^ 2) (q₀ j)) = q₀ j
    exact w412945 (hq₀ j)
  have t₁ : ∀ j, w800194 t j true = q₁ j := fun j => by
    change w548488 (w984790 (w j * σ.w095456 ^ 2) (q₁ j)) = q₁ j
    exact w412945 (hq₁ j)
  refine ⟨t, fun j => ?_, fun j => ?_⟩
  · rw [t₀, e₀ j, hp.w971974]
  · rw [← w291325, t₀, t₁, hp.w531301 (σ.base 1) _ (hq₁ j), ← hp.w971974, ← e₀ j,
      e₁ j]

omit [IsAlgClosed k₀] [w523590 k₀ K₀] [CharZero k₀] in
private theorem v420879.w681848 (h : σ.v420879 x y G₀ N₀) {J : Type} [Fintype J] [DecidableEq J] {w : J → ℕ}
    (m : J → k₀[X][Y]) {s : J → K₀} (t : w659671 w σ.w095456 → k₀)
    (w082701 : ∀ j, σ.w777204 x y G₀ (w j) (w800194 t j false) = s j) (c : k₀[X][Y])
    (hc : aevalAeval x y c = ∑ j, aevalAeval x y (m j) *
      (s j * aevalAeval x y (derivative (G₀ σ.w827718)) ^ (w j * σ.w095456))) :
    G₀ σ.w827718 ∣ c - ∑ l, t l • w412864 G₀ N₀ w m none l := by
  obtain ⟨hp, -, hy⟩ := h.w915059.w761204
  rw [← hp.w316870, w330275, map_sub, hc, map_sum, sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← w082701 j, w777204, w916766, div_mul_cancel₀ _ (pow_ne_zero _ hy), map_mul]

end Field

omit [∀ o, CharZero (k o)] in
private theorem w983577.w097019 (h : σ.w983577 ev ξ υ G N) {J : Type} {w : J → ℕ}
    (t : w659671 w σ.w095456 → B) (j : J)
    (hT : σ.v601116 G N (σ.base 1) (w j) (w800194 t j false) (w800194 t j true)) :
    σ.w086522 ev ξ υ G (w j) (w800194 t j false) := by
  refine ⟨w096936 _, fun o => ?_⟩
  have hp := (h o).w915059
  have hT' := w058200 (ev o) hT
  simp only [w800194, ← w104757] at hT'
  have := hp.w910019 (h o).cover ((hp.w531301 (σ.base 1) _ (w096936 _)).1 hT')
  rwa [w104757] at this

omit [∀ o, IsAlgClosed (k o)] [∀ o, w523590 (k o) (K o)] [∀ o, CharZero (k o)] in
theorem w983577.v730958 (h : σ.w983577 ev ξ υ G N) (hB : v140110 ev) (c : σ.Γ) :
    (G c).Monic ∧ (G c).coeff σ.w095456 = 1 ∧ w856334 σ.w095456 (G c) ∧ w856334 (G c).natDegree (G c) := by
  obtain ⟨hm, hc, hn⟩ := hB.v730958 (fun o => (h o).w915059.monic c) fun o => (h o).natDegree_eq c
  refine ⟨hm, hc, hB.w641877 fun o => (h o).w915059.w639936 c, ?_⟩
  rcases subsingleton_or_nontrivial B with hs | hs
  · intro i j hij
    exact absurd (Subsingleton.elim _ _) hij
  · have : σ.w095456 ≤ (G c).natDegree := le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero)
    have e := le_antisymm hn this
    rw [e]
    exact hB.w641877 fun o => (h o).w915059.w639936 c

theorem w983577.w023067 (h : σ.w983577 ev ξ υ G N) (hB : v140110 ev) (c : σ.Γ) {w : ℕ}
    (hw : 0 < w) {u : B[X][Y]} (hu : σ.w086522 ev ξ υ G w u) :
    ∃ A : v126896 (w * σ.w095456 ^ 2) → B, σ.v601116 G N c w u (w548488 A) := by
  let T' o := w868974 (fun s => (N s).map (mapRingHom (ev o))) c (w * σ.w095456 ^ 2)
    (w420692 (fun c => (G c).map (mapRingHom (ev o))) (fun s => (N s).map (mapRingHom (ev o))) c w)
  have key : ∀ o, ∃ q : (k o)[X][Y], w856334 (w * σ.w095456 ^ 2) q ∧
      (G σ.w827718).map (mapRingHom (ev o)) ∣ (u * w906691 G N c w).map (mapRingHom (ev o)) - T' o q := by
    intro o
    have hp := (h o).w915059
    obtain ⟨q, hq, e⟩ := hp.w835323 (w223424 _ _) c hw (hu.2 o)
    refine ⟨q, hq, ?_⟩
    have := (w283777 _ _ c w _ q).1 ((hp.w531301 c _ hq).2 e)
    rwa [Polynomial.map_mul, w715238]
  exact hB.v946883 (h.v730958 hB σ.w827718).1 (w868974 N c (w * σ.w095456 ^ 2) (w420692 G N c w))
    T' (fun o q => by rw [w947978, w793543]) key

theorem w983577.w160280 (h : σ.w983577 ev ξ υ G N) (hB : v140110 ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (c : B[X][Y]) (m : J → B[X][Y])
    (w050337 : ∀ o, ∃ s : J → K o, (∀ j, s j ∈ w943667 (k o) (ξ o) (w j)) ∧
      aevalAeval (ξ o) (υ o) (c.map (mapRingHom (ev o))) =
        ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ (w j * σ.w095456))) :
    ∃ u : J → B[X][Y], (∀ j, σ.w086522 ev ξ υ G (w j) (u j)) ∧ G σ.w827718 ∣ c - ∑ j, m j * u j := by
  classical
  have key : ∀ o, ∃ t : w659671 w σ.w095456 → k o, ∀ e : Option J,
      (G σ.w827718).map (mapRingHom (ev o)) ∣ (e.elim c fun _ => 0).map (mapRingHom (ev o)) -
        ∑ l, t l • (w412864 G N w m e l).map (mapRingHom (ev o)) := by
    intro o
    obtain ⟨s, hs, hc⟩ := w050337 o
    obtain ⟨t, w082701, w592256⟩ := (h o).w067893 hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, fun e => ?_⟩
    simp only [w789296]
    cases e with
    | none => exact (h o).w681848 _ t w082701 _ hc
    | some j => simpa only [Option.elim, Polynomial.map_zero, zero_sub, dvd_neg] using w592256 j
  obtain ⟨t, ht⟩ := hB.w439489 (fun _ => (h.v730958 hB σ.w827718).1) (w412864 G N w m) key
  have hT : ∀ j, σ.v601116 G N (σ.base 1) (w j) (w800194 t j false) (w800194 t j true) := fun j =>
    (w291325 G N w m t j).2 (by simpa only [Option.elim, zero_sub, dvd_neg] using ht (some j))
  refine ⟨fun j => w800194 t j false, fun j => h.w097019 t j (hT j), ?_⟩
  simpa only [Option.elim, w330275] using ht none

theorem w983577.w461884 (h : σ.w983577 ev ξ υ G N) (hB : v140110 ev) {J : Type} [Fintype J]
    {w : J → ℕ} (hw : ∀ j, 0 < w j) (m : J → B[X][Y]) (j₀ : J) (c : ℕ) (Z : ∀ o, Set (v921748 (k o) (K o)))
    (w512847 : ∀ o, Finite (Z o) ∧ Nat.card (Z o) ≤ c)
    (w050337 : ∀ o, ∀ Q ∈ Z o, ∃ s : J → K o, (∀ j, s j ∈ w943667 (k o) (ξ o) (w j)) ∧
      ∑ j, aevalAeval (ξ o) (υ o) ((m j).map (mapRingHom (ev o))) * (s j *
          aevalAeval (ξ o) (υ o) (derivative ((G σ.w827718).map (mapRingHom (ev o)))) ^ (w j * σ.w095456)) = 0 ∧
      w279540 ((w j₀ : ℤ) • w963748 (k o) (ξ o)) (s j₀) Q) :
    ∃ u : J → B[X][Y], (∀ j, σ.w086522 ev ξ υ G (w j) (u j)) ∧ G σ.w827718 ∣ ∑ j, m j * u j ∧
      ∀ o, ∀ Q ∈ Z o, w279540 ((w j₀ : ℤ) • w963748 (k o) (ξ o)) (σ.w487675 ev ξ υ G o (w j₀) (u j₀)) Q := by
  classical
  have : ∀ o, Finite (Z o) := fun o => (w512847 o).1
  let e o : ∀ j, v126896 (w j * σ.w095456 ^ 2) → K o := fun j q =>
    σ.w777204 (ξ o) (υ o) (fun c => (G c).map (mapRingHom (ev o))) (w j)
      (monomial q.1.2.val (monomial q.1.1.val 1))
  let U : ∀ o, Z o → Submodule (k o) (w659671 w σ.w095456 → k o) := fun o Q =>
    (w078326 Q.1 (((w j₀ : ℤ) • w963748 (k o) (ξ o)) Q.1 - 1)).comap (w461816 (e o) j₀)
  have key : ∀ o (Q : Z o), ∃ t : w659671 w σ.w095456 → k o, t ∉ U o Q ∧ ∀ e : Option J,
      (G σ.w827718).map (mapRingHom (ev o)) ∣ ∑ l, t l • (w412864 G N w m e l).map (mapRingHom (ev o)) := by
    intro o Q
    obtain ⟨s, hs, hc, hex⟩ := w050337 o Q.1 Q.2
    obtain ⟨t, w082701, w592256⟩ := (h o).w067893 hw (fun j => (m j).map (mapRingHom (ev o))) hs
    refine ⟨t, ?_, fun e => ?_⟩
    · rw [Submodule.mem_comap, w029075, w291941, w082701, hex, WithZero.exp_le_exp]
      omega
    · simp only [w789296]
      cases e with
      | none =>
        have := (h o).w681848 _ t w082701 0 (by rw [map_zero, hc])
        simpa only [zero_sub, dvd_neg] using this
      | some j => exact w592256 j
  obtain ⟨t, ht, hU⟩ := hB.w596075 (fun _ => (h.v730958 hB σ.w827718).1) (w412864 G N w m) c
    (fun o => Z o) (fun o => (w512847 o).2) U key
  have hT : ∀ j, σ.v601116 G N (σ.base 1) (w j) (w800194 t j false) (w800194 t j true) := fun j =>
    (w291325 G N w m t j).2 (ht (some j))
  have hreg : ∀ j, σ.w086522 ev ξ υ G (w j) (w800194 t j false) := fun j =>
    h.w097019 t j (hT j)
  refine ⟨fun j => w800194 t j false, hreg, by simpa only [w330275] using ht none, fun o Q hQ => ?_⟩
  have hn := hU o ⟨Q, hQ⟩
  rw [Submodule.mem_comap, w029075, w291941] at hn
  simp only [w800194, w104757] at hn
  exact w601362 ((w459524.1 ((hreg j₀).2 o)) Q) hn

end v088177

end w439130.w250134
