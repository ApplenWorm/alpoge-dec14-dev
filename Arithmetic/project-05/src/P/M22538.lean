module
public import P.M62305
public import P.M81211
public import P.M44118
public import P.M14500
public import Q.M31110

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial w439130

section w206673
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w152753 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [w711854.w763967] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

private theorem w717444 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : w300491 p ι S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : v129527 K (fun _ : ι => n) →+* S)
      (w317477 p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine w711854.w763967.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((w317477 p (fun _ : ι => n) K l).coeff j) = _
  rw [show (w317477 p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : v973332 fun _ : ι => n) from dif_pos hj]
  exact w695311 z _

private theorem w506877 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : w300491 p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : v129527 K dep →+* S) (WittVector.map (C : K →+* v129527 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

private theorem w319913 {ι : Type} {dep : ι → ℕ} (Φ : w548559.w560912 (v129527 K dep)) (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : w548559.w265716 Φ 0 m (WittVector.map (C : K →+* v129527 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem w650195 {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : w548559.w560912 (v129527 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (v129527 K dep))
    (hw : ∀ b, w548559.w265716 Φ γ m (w b)) : w548559.w265716 Φ γ m (∑ b, WittVector.map (C : K →+* v129527 K dep) (c b) * w b) :=
  w548559.w265716.v078602 fun b _ => ((w319913 Φ hΦ m (c b)).mul (hw b)).v712382 (zero_add γ)

private theorem w279083 {ι ι' : Type} {w103486 : ι' → ℕ} (Φ : w548559.w560912 (v129527 K w103486)) {γ : ℤ} {m : ℕ}
    (z : w300491 p ι (v129527 K w103486)) (l : ι) (h : w548559.w265716 Φ γ m (z l)) :
    w548559.w265716 Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : v129527 K (fun _ : ι => m + 1) →+* v129527 K w103486)
      (w317477 p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [w711854.w763967.1 (w717444 (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem w008981 (m : ℕ) (l : ι) :
    w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (w317477 p (fun _ : ι => m + 1) K l) :=
  (w278581 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).v712382 (by simp)

private theorem w864775 (m : ℕ) (l : ι) :
    w548559.w265716 (w548559.w178168 K fun v : v973332 (fun _ : ι => m + 1) => -(w544844 p (m + 1) Finset.univ v : ℤ)) (-1) m
      (w317477 p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (w317477 p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : v973332 fun _ : ι => m + 1) from dif_pos hj']
  have h := w548559.w901833 (R := K) (fun v : v973332 (fun _ : ι => m + 1) => -(w544844 p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(w544844 (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p : ℤ) ^ j := by
    simp [w544844]
  rwa [hw] at h

private theorem w433993 {m : ℕ} {P : v129527 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ w271546 p (fun _ : ι => m + 1) K 1 γ := by
  have h := w270500.w957321 (p := p) (fun _ => le_rfl) hP
  simp only [w270500.w263582] at h
  exact w606670.2 fun a ha => (w606670.1 h a ha).trans hx

private theorem w159335 {m : ℕ} {z : WittVector p (v129527 K fun _ : ι => m + 1)} {c : ℕ}
    (hz : w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ w271546 p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  w433993 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

private theorem w108193 {m : ℕ} {z : WittVector p (v129527 K fun _ : ι => m + 1)}
    (hu : w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : w548559.w265716 (w548559.w178168 K fun v : v973332 (fun _ : ι => m + 1) => -(w544844 p (m + 1) Finset.univ v : ℤ)) (-1) m z)
    {l : ℕ} (hl : l < m + 1) :
    z.coeff l ∈ w548977 p (fun _ : ι => m + 1) K 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 := hu l (Nat.le_of_lt_succ hl)
  have h2 := hd l (Nat.le_of_lt_succ hl)
  rw [show (1 : ℤ) * (p : ℤ) ^ l = ((p ^ l : ℕ) : ℤ) by push_cast; ring] at h1
  rw [show (-1 : ℤ) * (p : ℤ) ^ l = -((p ^ l : ℕ) : ℤ) by push_cast; ring] at h2
  have w860464 := w548559.w335715.1 h1
  have h2' := w548559.w978790.1 h2
  refine w423200.2 fun a ha => ?_
  have hw : Finsupp.weight (w544844 p (m + 1) Finset.univ) a = p ^ l := le_antisymm (w860464 a ha) (h2' a ha)
  have h3 := w965482 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
  simp only [w270500.w263582, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

private theorem w872616 {ι' : Type} [Fintype ι'] [DecidableEq ι'] {m : ℕ}
    (z : w300491 p ι (v129527 K fun _ : ι' => m + 1)) (c : ℕ)
    (hz : ∀ l, w548559.w265716 (w100584 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ) (c : ℤ) m (z l))
    {Q : v129527 K fun _ : ι => m + 1} {γ : ℝ} (hQ : Q ∈ w271546 p (fun _ : ι => m + 1) K 1 γ) :
    ev K (fun _ : ι => m + 1) z Q ∈ w271546 p (fun _ : ι' => m + 1) K 1 (c * γ) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hmem : ev K (fun _ : ι => m + 1) z Q ∈
      (w100584 p (fun _ : ι' => m + 1) K (m + 1) Finset.univ).F ((c : ℤ) * ⌊γ * (p : ℝ) ^ m⌋) := by
    show aeval (fun v : v973332 (fun _ : ι => m + 1) => (z v.1.1).coeff v.1.2) Q ∈ _
    refine w548559.w560912.w380315 _ w270500.w994173 (fun c' => w270500.w475253 c')
      (fun v : v973332 (fun _ : ι => m + 1) => (c : ℤ) * (w544844 p (m + 1) Finset.univ v : ℤ)) _ _ Q
      (fun v _ => ?_) (fun a ha => ?_)
    · have h := hz v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      have hw : (w544844 p (m + 1) Finset.univ v : ℤ) = (p : ℤ) ^ v.1.2 := by simp [w544844]
      rw [hw]
      exact h
    · have h1 := w965482 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ => le_rfl) Finset.univ a
      simp only [w270500.w263582] at h1
      have h2 : v957260 p 1 a ≤ γ := w606670.1 hQ a ha
      have h3 : (Finsupp.weight (w544844 p (m + 1) Finset.univ) a : ℝ) ≤ γ * (p : ℝ) ^ m := by
        have h4 : (Finsupp.weight (w544844 p (m + 1) Finset.univ) a : ℝ) * p ≤ γ * (p : ℝ) ^ m * p := by
          rw [h1, mul_assoc, ← pow_succ]
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        exact le_of_mul_le_mul_right h4 hp
      have h5 : (Finsupp.weight (w544844 p (m + 1) Finset.univ) a : ℤ) ≤ ⌊γ * (p : ℝ) ^ m⌋ :=
        Int.le_floor.2 (by exact_mod_cast h3)
      have w911673 : Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => (c : ℤ) * (w544844 p (m + 1) Finset.univ v : ℤ)) a =
          (c : ℤ) * (Finsupp.weight (w544844 p (m + 1) Finset.univ) a : ℤ) := by
        simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Nat.cast_sum, mul_left_comm]
      rw [w911673]
      exact mul_le_mul_of_nonneg_left h5 (by positivity)
  refine w433993 hmem ?_
  have hf := Int.floor_le (γ * (p : ℝ) ^ m)
  push_cast
  calc (c : ℝ) * ⌊γ * (p : ℝ) ^ m⌋ * p / (p : ℝ) ^ (m + 1) ≤ c * (γ * (p : ℝ) ^ m) * p / (p : ℝ) ^ (m + 1) := by
        gcongr
    _ = c * γ := by field_simp; ring
end w206673

section w276821
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K]

private theorem w817833 {S : Type} [CommRing S] [Algebra K S] (m N : ℕ) (e : Fin N → ℕ)
    (w201609 : Matrix (Fin N) (Fin N) (WittVector p K)) (z : w300491 p (Fin (N + 1)) S) (j : Fin N) :
    WittVector.truncate (m + 1)
        (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : v129527 K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (w486480 p K m N e) :
              v129527 K (fun _ : Fin N => m + 1) →+* v129527 K (fun _ : Fin (N + 1) => m + 1))
            (w258180 p K m N w201609 j))) =
      WittVector.truncate (m + 1) (∑ k, WittVector.map (algebraMap K S) (w201609 j k) * (z 0 ^ e k * z k.succ)) := by
  have hu : ∀ k, WittVector.truncate (m + 1)
      (WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : v129527 K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (w486480 p K m N e) :
            v129527 K (fun _ : Fin N => m + 1) →+* v129527 K (fun _ : Fin (N + 1) => m + 1))
          (w317477 p (fun _ : Fin N => m + 1) K k))) = WittVector.truncate (m + 1) (z 0 ^ e k * z k.succ) := by
    intro k
    rw [w152753 _ (w717444 (m + 1) (w486480 p K m N e) k)]
    simp only [w486480, map_mul, map_pow, w717444]
  have hsum : WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : v129527 K (fun _ : Fin (N + 1) => m + 1) →+* S)
        (WittVector.map (ev K (fun _ : Fin N => m + 1) (w486480 p K m N e) :
            v129527 K (fun _ : Fin N => m + 1) →+* v129527 K (fun _ : Fin (N + 1) => m + 1))
          (w258180 p K m N w201609 j)) =
      ∑ k, WittVector.map (algebraMap K S) (w201609 j k) *
        WittVector.map (ev K (fun _ : Fin (N + 1) => m + 1) z : v129527 K (fun _ : Fin (N + 1) => m + 1) →+* S)
          (WittVector.map (ev K (fun _ : Fin N => m + 1) (w486480 p K m N e) :
              v129527 K (fun _ : Fin N => m + 1) →+* v129527 K (fun _ : Fin (N + 1) => m + 1))
            (w317477 p (fun _ : Fin N => m + 1) K k)) := by
    simp only [w258180, map_sum, map_mul, w506877, MvPolynomial.algebraMap_eq]
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, map_mul, hu k]

variable {p}

private theorem w015193 {m N : ℕ} (r : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ r)
    (w201609 : Matrix (Fin N) (Fin N) (WittVector p K)) (l : Fin N) :
    w548559.w265716 (w100584 p (fun _ : Fin (N + 1) => m + 1) K (m + 1) Finset.univ) ((r + 1 : ℕ) : ℤ) m
      (w300491.map (ev K (fun _ : Fin N => m + 1) (w486480 p K m N e) :
          v129527 K (fun _ : Fin N => m + 1) →+* v129527 K (fun _ : Fin (N + 1) => m + 1)) (w258180 p K m N w201609) l) := by
  show w548559.w265716 _ _ m (WittVector.map _ (∑ k, _))
  rw [map_sum]
  refine w548559.w265716.v078602 fun k _ => ?_
  rw [map_mul, w506877, MvPolynomial.algebraMap_eq]
  refine (w548559.w265716.mul (w319913 _ (fun c => w548559.w789809 _ c) m (w201609 l k)) ?_).v712382 (zero_add _)
  refine w279083 _ (w486480 p K m N e) k ?_
  have h := ((w008981 (p := p) (K := K) m (0 : Fin (N + 1))).pow (e k)).mul (w008981 (p := p) (K := K) m k.succ)
  refine (h.mono w270500.w994173 ?_)
  have := he k
  push_cast
  omega
end w276821

section H1
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

theorem w098278 {K : Type} [Field K] (m : ℕ) (e : Fin N → ℕ) (he : ∀ k, e k ≤ w818331 N t)
    (w201609 : Matrix (Fin N) (Fin N) (WittVector p K)) {Q : v129527 K fun _ : Fin N => m + 1} {γ : ℝ}
    (hQ : Q ∈ w271546 p (fun _ : Fin N => m + 1) K 1 γ) :
    ev K (fun _ : Fin N => m + 1) (w486480 p K m N e) (ev K (fun _ : Fin N => m + 1) (w258180 p K m N w201609) Q) ∈
      w271546 p (fun _ : Fin (N + 1) => m + 1) K 1 ((w818331 N t + 1) * γ) := by
  rw [w968919 (ev K (fun _ : Fin N => m + 1) (w486480 p K m N e)) (w258180 p K m N w201609) Q]
  have h := w872616 _ (w818331 N t + 1) (w015193 (w818331 N t) e he w201609) hQ
  push_cast at h
  exact h

private theorem w963925 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w557112 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (w557112 i f)

theorem w941220 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w557112 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (f : Fin q) :
    (w784456 p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (w080701.w702044 p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (w963925 p N q d σ B w557112 i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold w784456 at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem w074833 (M : ℤ) (i : Fin d) (g : w111218 N q (w818331 N t))
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (k : Fin (N + 1)) :
    w548559.w265716 (w100584 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w907265 N q t + 1)
      Finset.univ) 1 (w907265 N q t) (w700831 p N q d t M i g a k) := by
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [w700831, Fin.cases_zero]
    exact w008981 _ _
  · simp only [w700831, Fin.cases_succ]
    exact w650195 _ (fun c => w548559.w789809 _ c) _ _ fun b => w008981 _ _

theorem w646626 (M : ℤ) (i : Fin d) (g : w111218 N q (w818331 N t))
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (k : Fin (N + 1)) {l : ℕ} (hl : l < w907265 N q t + 1) :
    (w700831 p N q d t M i g a k).coeff l ∈ w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
      (w080701.w702044 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (w907265 N q t + 1)) := by
  have h := w159335 (c := 1) (w074833 p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem w661582 (i : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (j : Fin N) {l : ℕ}
    (hl : l < w907265 N q t + 1) :
    (w678172 p N q d t (w907265 N q t + 1) i a j).coeff l ∈
      w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (w907265 N q t + 1)) := by
  have h := w159335 (c := 1)
    (w650195 _ (fun c => w548559.w789809 _ c) a _ fun b => w008981 (p := p) (K := w080701.w702044 p) (ι := w549288 N q d (w818331 N t) × Fin d) _ (w549288.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem w343885 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : w111218 N q (w818331 N t))
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (j : Fin N) {l : ℕ} (hl : l < w907265 N q t + 1) :
    (w869240 p N q d t σ B M i g a j).coeff l ∈
      w548977 p (fun _ : w813276 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (w907265 N q t + 1)) :=
  w108193
    (w650195 _ (fun c => w548559.w789809 _ c) _ _ fun k =>
      w650195 _ (fun c => w548559.w789809 _ c) a _ fun b => w008981 (p := p) (K := w080701.w702044 p) (ι := w813276 N q d (w818331 N t) × Fin d) _ _)
    (w650195 _ (fun c => w548559.w789809 _ c) _ _ fun k =>
      w650195 _ (fun c => w548559.w789809 _ c) a _ fun b => w864775 (p := p) (K := w080701.w702044 p) (ι := w813276 N q d (w818331 N t) × Fin d) _ _) hl

theorem w188264 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : w111218 N q (w818331 N t))
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (j : Fin N) {l : ℕ} (hl : l < w907265 N q t + 1) :
    (w050026 p N q d t σ B M i g a j).coeff l ∈
      w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) 1
        ((w818331 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (w907265 N q t + 1))) := by
  have hX : X (⟨(j, l), hl⟩ : v973332 fun _ : Fin N => w907265 N q t + 1) ∈
      w271546 p (fun _ : Fin N => w907265 N q t + 1) (w080701.w702044 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (w907265 N q t + 1)) := by
    have h := w548559.w901833 (R := w080701.w702044 p)
      (fun v : v973332 (fun _ : Fin N => w907265 N q t + 1) => (w544844 p (w907265 N q t + 1) Finset.univ v : ℤ)) ⟨(j, l), hl⟩
    have hw : (w544844 (dep := fun _ : Fin N => w907265 N q t + 1) p (w907265 N q t + 1) Finset.univ ⟨(j, l), hl⟩ : ℤ) =
        (p : ℤ) ^ l := by
      simp [w544844]
    rw [hw] at h
    exact w433993 (x := (p : ℤ) ^ l) h (le_of_eq (by push_cast; ring))
  have h1 := w098278 p N t (w907265 N q t) (fun k => (g.2 k : ℕ)) (fun k => Nat.lt_succ_iff.mp (g.2 k).2)
    (w784456 p N q d σ B i g.1) hX
  have h2 := w872616 _ 1 (w074833 p N q d t M i g a) h1
  rw [Nat.cast_one, one_mul] at h2
  have he : (w050026 p N q d t σ B M i g a j).coeff l =
      ev (w080701.w702044 p) (fun _ : Fin (N + 1) => w907265 N q t + 1) (w700831 p N q d t M i g a)
        (ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1)
          (w486480 p (w080701.w702044 p) (w907265 N q t) N fun k => (g.2 k : ℕ))
          (ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1)
            (w258180 p (w080701.w702044 p) (w907265 N q t) N (w784456 p N q d σ B i g.1)) (X ⟨(j, l), hl⟩))) := by
    have hx : ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1)
        (w258180 p (w080701.w702044 p) (w907265 N q t) N (w784456 p N q d σ B i g.1)) (X ⟨(j, l), hl⟩) =
        (w258180 p (w080701.w702044 p) (w907265 N q t) N (w784456 p N q d σ B i g.1) j).coeff l := w695311 _ _
    rw [hx]
    simp only [w050026, w300491.map, WittVector.map_coeff]
    rfl
  rw [he]
  exact h2

private theorem w267056 {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A) (β : Fin N → Fin N → A)
    (w552650 w290106 u : A) (e : Fin N → ℕ) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A) (j : Fin N)
    (hm : w552650 * w290106 = 1) (w690522 : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u ^ e k * ∑ b, w552650 * a b * y' k b) +
      ∑ k, c k * w552650 * ∑ b, a b * (w290106 * ∑ l, β k l * y b l - u ^ e k * y' k b) := by
  have h1 : ∀ k, c k * (u ^ e k * ∑ b, w552650 * a b * y' k b) +
      c k * w552650 * ∑ b, a b * (w290106 * ∑ l, β k l * y b l - u ^ e k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u ^ e k * (w552650 * a b * y' k b)) +
        c k * w552650 * (a b * (w290106 * ∑ l, β k l * y b l - u ^ e k * y' k b)) = a b * ∑ l, c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u ^ e k * ∑ b, w552650 * a b * y' k b) = ∑ b, c k * (u ^ e k * (w552650 * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * w552650 * ∑ b, a b * (w290106 * ∑ l, β k l * y b l - u ^ e k * y' k b) =
        ∑ b, c k * w552650 * (a b * (w290106 * ∑ l, β k l * y b l - u ^ e k * y' k b)) := by
      rw [Finset.mul_sum]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => h2 b
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  have h3 : ∀ l, ∑ k, c k * β k l * y b l = (if j = l then 1 else 0) * y b l := by
    intro l
    rw [← Finset.sum_mul, w690522 l]
  simp only [h3, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

private theorem w403407 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : w111218 N q (w818331 N t)) (k : Fin N) (b : Fin (N - 1)) :
    w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1) (w654190 N q d t g k b, i) =
      (M : WittVector p (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)) ^ w818331 N t *
          ∑ l, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p)
              fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (σ i (B g.1 k l)) *
            w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.y b l, i) -
        w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.u g, i) ^ (g.2 k : ℕ) *
          w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.y' g k b, i) := by
  simp only [w825996, w313563, w693312, w654190, w754774, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem w546917 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : w111218 N q (w818331 N t))
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (j : Fin N) :
    WittVector.truncate (w907265 N q t + 1) (w050026 p N q d t σ B M i g a j) =
      WittVector.truncate (w907265 N q t + 1) (∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w784456 p N q d σ B i g.1 j k) *
        (w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w887179 p N t M) * WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (a b) * w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.y' g k b, i))) := by
  have h := w817833 p (w907265 N q t) N (fun k => (g.2 k : ℕ)) (w784456 p N q d σ B i g.1)
    (w700831 p N q d t M i g a) j
  have e1 : w050026 p N q d t σ B M i g a j =
      WittVector.map (ev (w080701.w702044 p) (fun _ : Fin (N + 1) => w907265 N q t + 1) (w700831 p N q d t M i g a) :
          v129527 (w080701.w702044 p) (fun _ : Fin (N + 1) => w907265 N q t + 1) →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)
        (WittVector.map (ev (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1)
            (w486480 p (w080701.w702044 p) (w907265 N q t) N fun k => (g.2 k : ℕ)) :
            v129527 (w080701.w702044 p) (fun _ : Fin N => w907265 N q t + 1) →+* v129527 (w080701.w702044 p) (fun _ : Fin (N + 1) => w907265 N q t + 1))
          (w258180 p (w080701.w702044 p) (w907265 N q t) N (w784456 p N q d σ B i g.1) j)) := by
    simp only [w050026, w300491.map, AlgHom.toRingHom_eq_coe]
  have e2 : ∑ k, WittVector.map (algebraMap (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)) (w784456 p N q d σ B i g.1 j k) *
      (w700831 p N q d t M i g a 0 ^ (g.2 k : ℕ) * w700831 p N q d t M i g a k.succ) = ∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w784456 p N q d σ B i g.1 j k) *
        (w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w887179 p N t M) * WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (a b) * w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.y' g k b, i)) := by
    simp only [w700831, Fin.cases_zero, Fin.cases_succ, MvPolynomial.algebraMap_eq, map_mul]
  rw [e1, h, e2]

private theorem w606133 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : w111218 N q (w818331 N t)) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (j : Fin N) :
    WittVector.truncate (w907265 N q t + 1) (w896612 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a j) =
      WittVector.truncate (w907265 N q t + 1) (∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w784456 p N q d σ B i g.1 j k) * WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w887179 p N t M) *
        ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (a b) * ((M : WittVector p (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)) ^ w818331 N t *
          ∑ l, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (σ i (B g.1 k l)) * w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.y b l, i) -
            w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.u g, i) ^ (g.2 k : ℕ) * w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.y' g k b, i))) := by
  have w686919 : WittVector.truncate (w907265 N q t + 1) (w896612 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a j) =
      WittVector.truncate (w907265 N q t + 1)
        (∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w784456 p N q d σ B i g.1 j k * w887179 p N t M) *
          ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (a b) * w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1) (w654190 N q d t g k b, i)) := by
    simp only [w896612, w869240, w300491.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, w506877,
      MvPolynomial.algebraMap_eq, w717444]
  have w694113 : (∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w784456 p N q d σ B i g.1 j k * w887179 p N t M) *
      ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (a b) * w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1) (w654190 N q d t g k b, i)) = ∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w784456 p N q d σ B i g.1 j k) * WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w887179 p N t M) *
        ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (a b) * ((M : WittVector p (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)) ^ w818331 N t *
          ∑ l, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (σ i (B g.1 k l)) * w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.y b l, i) -
            w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.u g, i) ^ (g.2 k : ℕ) * w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.y' g k b, i)) := by
    simp only [map_mul, w403407]
  rw [w686919, w694113]

theorem w486384 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (w557112 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : w111218 N q (w818331 N t))
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (j : Fin N) :
    WittVector.truncate (w907265 N q t + 1) (w678172 p N q d t (w907265 N q t + 1) i a j) =
      WittVector.truncate (w907265 N q t + 1)
        ((w050026 p N q d t σ B M i g a + w896612 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a) j) := by
  have w646646 : (M : WittVector p (w080701.w702044 p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (w080701.w702044 p)).coeff 0 = (M : w080701.w702044 p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (w080701.w702044 p) p M).1 h0)
  have hm : WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w887179 p N t M) * (M : WittVector p (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)) ^ w818331 N t = 1 := by
    have h1 : w887179 p N t M * (M : WittVector p (w080701.w702044 p)) ^ w818331 N t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ w646646).pow _)
    have h2 := congrArg (WittVector.map (p := p) (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have w690522 : ∀ l, ∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w784456 p N q d σ B i g.1 j k) * WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (σ i (B g.1 k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : w784456 p N q d σ B i g.1 * (B g.1).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (w963925 p N q d σ B w557112 i g.1)
    have h := congrArg (fun A => WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : w678172 p N q d t (w907265 N q t + 1) i a j = (∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w784456 p N q d σ B i g.1 j k) *
        (w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.u g, i) ^ (g.2 k : ℕ) *
          ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w887179 p N t M) * WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (a b) * w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.y' g k b, i))) + (∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w784456 p N q d σ B i g.1 j k) * WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w887179 p N t M) *
        ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (a b) * ((M : WittVector p (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)) ^ w818331 N t *
          ∑ l, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (σ i (B g.1 k l)) * w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.y b l, i) -
            w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.u g, i) ^ (g.2 k : ℕ) * w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.y' g k b, i))) := by
    simp only [w678172]
    exact w267056 (fun k => WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w784456 p N q d σ B i g.1 j k)) (fun k l => WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (σ i (B g.1 k l)))
      (WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w887179 p N t M)) ((M : WittVector p (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)) ^ w818331 N t) (w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.u g, i)) (fun k => (g.2 k : ℕ))
      (fun b => WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (a b)) (fun b l => w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.y b l, i)) (fun k b => w317477 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w549288.y' g k b, i)) j hm w690522
  rw [key, Pi.add_apply, map_add, map_add, w546917, w606133]

private theorem w150309 {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ) (w103486 : ι' → ℕ)
    (z : w300491 p ι (v129527 K w103486)) (c : κ → WittVector p K) (w : κ → WittVector p (v129527 K dep)) :
    WittVector.map (ev K dep z : v129527 K dep →+* v129527 K w103486) (∑ b, WittVector.map (C : K →+* v129527 K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* v129527 K w103486) (c b) * WittVector.map (ev K dep z : v129527 K dep →+* v129527 K w103486) (w b) := by
  simp only [map_sum, map_mul, w506877, MvPolynomial.algebraMap_eq]

private theorem w495154 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : w111218 N q (w818331 N t)) (k : Fin N) (b : Fin (N - 1)) :
    w548559.w265716 (w100584 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) (w907265 N q t + 1)
      Finset.univ) ((w818331 N t + 1 : ℕ) : ℤ) (w907265 N q t)
      (w825996 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w907265 N q t + 1) (w654190 N q d t g k b, i)) := by
  rw [w403407, sub_eq_add_neg]
  have hM' : w548559.w265716 (w100584 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p)
      (w907265 N q t + 1) Finset.univ) 0 (w907265 N q t)
      (M : WittVector p (v129527 (w080701.w702044 p) fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : w080701.w702044 p →+* v129527 (w080701.w702044 p)
      fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1)) M]
    exact w319913 _ (fun c => w548559.w789809 _ c) _ _
  have h1 := (hM'.pow (w818331 N t)).mul (w650195 _ (fun c => w548559.w789809 _ c)
    (fun l => σ i (B g.1 k l)) _ fun l => w008981 (p := p) (K := w080701.w702044 p) (ι := w549288 N q d (w818331 N t) × Fin d) (w907265 N q t) (w549288.y b l, i))
  have h2 := ((w008981 (p := p) (K := w080701.w702044 p) (ι := w549288 N q d (w818331 N t) × Fin d) (w907265 N q t) (w549288.u g, i)).pow (g.2 k : ℕ)).mul
    (w008981 (p := p) (K := w080701.w702044 p) (ι := w549288 N q d (w818331 N t) × Fin d) (w907265 N q t) (w549288.y' g k b, i))
  have hg : (g.2 k : ℕ) ≤ w818331 N t := Nat.lt_succ_iff.mp (g.2 k).2
  refine (h1.mono w270500.w994173 ?_).add (h2.mono w270500.w994173 ?_).v480196
  · push_cast
    omega
  · push_cast
    omega

theorem w270980 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N) (i : Fin d)
    (g : w111218 N q (w818331 N t)) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (j : Fin N) {l : ℕ}
    (hl : l < w907265 N q t + 1) :
    (w896612 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a j).coeff l ∈
      w271546 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p) 1
        ((w818331 N t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (w907265 N q t + 1))) := by
  have hz : w548559.w265716 (w100584 p (fun _ : w549288 N q d (w818331 N t) × Fin d => w907265 N q t + 1) (w080701.w702044 p)
      (w907265 N q t + 1) Finset.univ) ((w818331 N t + 1 : ℕ) : ℤ) (w907265 N q t)
      (w896612 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a j) := by
    simp only [w896612, w869240, w300491.map, AlgHom.toRingHom_eq_coe, w150309]
    exact w650195 _ (fun c => w548559.w789809 _ c) _ _ fun k =>
      w650195 _ (fun c => w548559.w789809 _ c) a _ fun b =>
        w279083 _ _ _ (w495154 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g k b)
  have h := w159335 hz hl
  push_cast at h
  exact h
end H1

end w439130.v447140.v804606
