import P.M05012
import P.M81211
import P.M44118
import P.M14500
import Q.M31110

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial w439130

section w206673
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w717444 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : w300491 p ι S)
    (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : v129527 K (fun _ : ι => n) →+* S)
      (w317477 p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine w711854.w763967.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((w317477 p (fun _ : ι => n) K l).coeff j) = _
  rw [show (w317477 p (fun _ : ι => n) K l).coeff j =
      X (⟨(l, j), hj⟩ : v973332 fun _ : ι => n) from dif_pos hj]
  exact w695311 z _

private theorem w506877 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : w300491 p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : v129527 K dep →+* S) (WittVector.map (C : K →+* v129527 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

private theorem w319913 {ι : Type} {dep : ι → ℕ} (Φ : w548559.w560912 (v129527 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) (m : ℕ)
    (c : WittVector p K) : w548559.w265716 Φ 0 m (WittVector.map (C : K →+* v129527 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

private theorem w650195 {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : w548559.w560912 (v129527 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K)
    (w : κ → WittVector p (v129527 K dep))
    (hw : ∀ b, w548559.w265716 Φ γ m (w b)) : w548559.w265716 Φ γ m
        (∑ b, WittVector.map (C : K →+* v129527 K dep) (c b) * w b) :=
  w548559.w265716.v078602 fun b _ => ((w319913 Φ hΦ m (c b)).mul (hw b)).v712382 (zero_add γ)

private theorem w279083 {ι ι' : Type} {w103486 : ι' → ℕ} (Φ : w548559.w560912 (v129527 K w103486))
    {γ : ℤ} {m : ℕ}
    (z : w300491 p ι (v129527 K w103486)) (l : ι) (h : w548559.w265716 Φ γ m (z l)) :
    w548559.w265716 Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z :
        v129527 K (fun _ : ι => m + 1) →+* v129527 K w103486)
      (w317477 p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [w711854.w763967.1 (w717444 (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem w008981 (m : ℕ) (l : ι) :
    w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (w317477 p (fun _ : ι => m + 1) K l) :=
  (w278581 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).v712382 (by simp)

private theorem w864775 (m : ℕ) (l : ι) :
    w548559.w265716 (w548559.w178168 K fun v : v973332 (fun _ : ι => m + 1) =>
        -(w544844 p (m + 1) Finset.univ v : ℤ)) (-1) m
      (w317477 p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (w317477 p (fun _ : ι => m + 1) K l).coeff j =
      X (⟨(l, j), hj'⟩ : v973332 fun _ : ι => m + 1) from dif_pos hj']
  have h := w548559.w901833 (R := K) (fun v : v973332 (fun _ : ι => m + 1) =>
      -(w544844 p (m + 1) Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(w544844 (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) =
      -1 * (p : ℤ) ^ j := by
    simp [w544844]
  rwa [hw] at h

private theorem w433993 {m : ℕ} {P : v129527 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x)
    (hx : (x : ℝ) * p / (p : ℝ) ^ (m + 1) ≤ γ) :
    P ∈ w271546 p (fun _ : ι => m + 1) K 1 γ := by
  have h := w270500.w957321 (p := p) (fun _ => le_rfl) hP
  simp only [w270500.w263582] at h
  exact w606670.2 fun a ha => (w606670.1 h a ha).trans hx

private theorem w159335 {m : ℕ} {z : WittVector p (v129527 K fun _ : ι => m + 1)} {c : ℕ}
    (hz : w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ}
    (hl : l < m + 1) :
    z.coeff l ∈ w271546 p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  w433993 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

private theorem w108193 {m : ℕ} {z : WittVector p (v129527 K fun _ : ι => m + 1)}
    (hu : w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : w548559.w265716 (w548559.w178168 K fun v : v973332 (fun _ : ι => m + 1) =>
        -(w544844 p (m + 1) Finset.univ v : ℤ)) (-1) m z)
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
  have hw : Finsupp.weight (w544844 p (m + 1) Finset.univ) a = p ^ l :=
      le_antisymm (w860464 a ha) (h2' a ha)
  have h3 := w965482 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1)
      (fun _ => le_rfl) Finset.univ a
  simp only [w270500.w263582, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end w206673

section Points
variable (p : ℕ) [Fact p.Prime] (N q d t : ℕ) {R : Type} [CommRing R]

private theorem w963925 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w557112 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    IsUnit ((B f).map (σ i)).det := by
  have h : ((B f).map (σ i)).det = σ i (B f).det := ((σ i).map_det (B f)).symm
  rw [h]
  exact WittVector.isUnit_of_coeff_zero_ne_zero _ (w557112 i f)

theorem w258959 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w557112 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d)
    (f : Fin q) :
    (w634090 p N q d σ B i f).det.coeff 0 ≠ 0 := by
  intro h0
  have h := congrArg (fun x : WittVector p (w080701.w702044 p) => x.coeff 0)
    (Matrix.det_nonsing_inv_mul_det _ (w963925 p N q d σ B w557112 i f))
  simp only [WittVector.mul_coeff_zero, WittVector.one_coeff_zero] at h
  unfold w634090 at h0
  rw [h0, zero_mul] at h
  exact zero_ne_one h

private theorem w207007 (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (k : Fin N) :
    w548559.w265716 (w100584 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (w401937 N q t + 1)
      Finset.univ) 1 (w401937 N q t) (w111473 p N q d t M i g a k) :=
  w650195 _ (fun c => w548559.w789809 _ c) _ _ fun b => w008981 _ _

theorem w322477 (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (k : Fin N) {l : ℕ} (hl : l < w401937 N q t + 1) :
    (w111473 p N q d t M i g a k).coeff l ∈ w271546 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
      (w080701.w702044 p) 1 ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (w401937 N q t + 1)) := by
  have h := w159335 (c := 1) (w207007 p N q d t M i g a k) hl
  rwa [Nat.cast_one, one_mul] at h

theorem w962078 {K : Type} [Field K] {m : ℕ}
    (w201609 : Matrix (Fin N) (Fin N) (WittVector p K)) (k : Fin N) {l : ℕ}
    (hl : l < m + 1) :
    (w258180 p K m N w201609 k).coeff l ∈ w271546 p (fun _ : Fin N => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1)) := by
  have h := w159335 (c := 1)
    (w650195 _ (fun c => w548559.w789809 _ c) (w201609 k) _ fun b =>
        w008981 (p := p) (K := K) m b) hl
  rwa [Nat.cast_one, one_mul] at h

theorem w302247 (i : Fin d) (a : Fin (N - 1) → WittVector p (w080701.w702044 p))
    (j : Fin N) {l : ℕ}
    (hl : l < w401937 N q t + 1) :
    (w946235 p N q d (w401937 N q t + 1) i a j).coeff l ∈
      w271546 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (w401937 N q t + 1)) := by
  have h := w159335 (c := 1)
    (w650195 _ (fun c => w548559.w789809 _ c) a _ fun b =>
        w008981 (p := p) (K := w080701.w702044 p) (ι := w295913 N q d × Fin d) _ (w295913.y b j, i)) hl
  rwa [Nat.cast_one, one_mul] at h

theorem w017291 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (j : Fin N) {l : ℕ} (hl : l < w401937 N q t + 1) :
    (w011266 p N q d t σ B M i g a j).coeff l ∈
      w548977 p (fun _ : w291855 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (w401937 N q t + 1)) :=
  w108193
    (w650195 _ (fun c => w548559.w789809 _ c) _ _ fun k =>
      w650195 _ (fun c => w548559.w789809 _ c) a _ fun b =>
          w008981 (p := p) (K := w080701.w702044 p) (ι := w291855 N q d × Fin d) _ _)
    (w650195 _ (fun c => w548559.w789809 _ c) _ _ fun k =>
      w650195 _ (fun c => w548559.w789809 _ c) a _ fun b =>
          w864775 (p := p) (K := w080701.w702044 p) (ι := w291855 N q d × Fin d) _ _) hl

private theorem w150309 {K : Type} [Field K] {ι ι' κ : Type} [Fintype κ] (dep : ι → ℕ)
    (w103486 : ι' → ℕ)
    (z : w300491 p ι (v129527 K w103486)) (c : κ → WittVector p K) (w : κ → WittVector p (v129527 K dep)) :
    WittVector.map (ev K dep z : v129527 K dep →+* v129527 K w103486)
        (∑ b, WittVector.map (C : K →+* v129527 K dep) (c b) * w b) =
      ∑ b, WittVector.map (C : K →+* v129527 K w103486) (c b) * WittVector.map
          (ev K dep z : v129527 K dep →+* v129527 K w103486) (w b) := by
  simp only [map_sum, map_mul, w506877, MvPolynomial.algebraMap_eq]

theorem w109954 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (j : Fin N) {l : ℕ} (hl : l < w401937 N q t + 1) :
    (w545571 p N q d t σ B M i g a j).coeff l ∈
      w271546 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1
        ((w362988 N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (w401937 N q t + 1))) := by
  have hz : w548559.w265716 (w100584 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
      (w401937 N q t + 1) Finset.univ)
      ((w362988 N q t + 1 : ℕ) : ℤ) (w401937 N q t) (w545571 p N q d t σ B M i g a j) := by
    simp only [w545571, w258180, w300491.map, AlgHom.toRingHom_eq_coe, w150309]
    exact w650195 _ (fun c => w548559.w789809 _ c) _ _ fun k => w279083 _ _ _
      ((((w008981 _ _).pow _).mul (w207007 p N q d t M i g a k)).v712382
          (by push_cast; ring))
  have h := w159335 hz hl
  push_cast at h
  exact h

private theorem w267056 {A : Type} [CommRing A] {N n : ℕ} (c : Fin N → A)
    (β : Fin N → Fin N → A)
    (w552650 w290106 : A) (u : Fin N → A) (a : Fin n → A) (y : Fin n → Fin N → A) (y' : Fin N → Fin n → A)
    (j : Fin N)
    (hm : w552650 * w290106 = 1) (w690522 : ∀ l, ∑ k, c k * β k l = if j = l then 1 else 0) :
    ∑ b, a b * y b j = ∑ k, c k * (u k * ∑ b, w552650 * a b * y' k b) +
      ∑ k, c k * w552650 * ∑ b, a b * (w290106 * ∑ l, β k l * y b l - u k * y' k b) := by
  have h1 : ∀ k, c k * (u k * ∑ b, w552650 * a b * y' k b) +
      c k * w552650 * ∑ b, a b * (w290106 * ∑ l, β k l * y b l - u k * y' k b) =
      ∑ b, a b * ∑ l, c k * β k l * y b l := by
    intro k
    have h2 : ∀ b, c k * (u k * (w552650 * a b * y' k b)) +
        c k * w552650 * (a b * (w290106 * ∑ l, β k l * y b l - u k * y' k b)) = a b * ∑ l,
            c k * β k l * y b l := by
      intro b
      have hs : ∑ l, c k * β k l * y b l = c k * ∑ l, β k l * y b l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      rw [hs]
      linear_combination (c k * a b * ∑ l, β k l * y b l) * hm
    have e1 : c k * (u k * ∑ b, w552650 * a b * y' k b) = ∑ b, c k * (u k * (w552650 * a b * y' k b)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    have e2 : c k * w552650 * ∑ b, a b * (w290106 * ∑ l, β k l * y b l - u k * y' k b) =
        ∑ b, c k * w552650 * (a b * (w290106 * ∑ l, β k l * y b l - u k * y' k b)) := by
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

private theorem w899339 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1) (w261161 N q d g k b, i) =
      (M : WittVector p (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1)) ^ w362988 N q t *
          ∑ l, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p)
              fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (σ i (B g k l)) *
            w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (w295913.y b l, i) -
        w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                (w295913.u g k, i) ^ w362988 N q t *
          w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (w295913.y' g k b, i) := by
  simp only [w671138, w404638, w826097, w261161, w327987, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
    eval₂_sum, RingHom.comp_apply]
  simp only [map_intCast]

private theorem w985815 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (M : ℤ) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (j : Fin N) :
    WittVector.truncate (w401937 N q t + 1) (w545571 p N q d t σ B M i g a j) =
      WittVector.truncate (w401937 N q t + 1) (∑ k,
          WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
              w401937 N q t + 1) (w634090 p N q d σ B i g j k) *
        (w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            (w295913.u g k, i) ^ w362988 N q t *
          ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
              w295913 N q d × Fin d => w401937 N q t + 1) (w909249 p N q t M) * WittVector.map
                      (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
                          w401937 N q t + 1) (a b) * w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
                              (w080701.w702044 p) (w295913.y' g k b, i))) := by
  simp only [w545571, w258180, w300491.map, AlgHom.toRingHom_eq_coe, w150309]
  simp only [map_sum (WittVector.truncate _), map_mul (WittVector.truncate _), w717444,
      w111473,
    map_mul (WittVector.map _)]

private theorem w389598 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (j : Fin N) :
    WittVector.truncate (w401937 N q t + 1) (w413976 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a j) =
      WittVector.truncate (w401937 N q t + 1) (∑ k,
          WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
              w401937 N q t + 1) (w634090 p N q d σ B i g j k) * WittVector.map
                  (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
                      w401937 N q t + 1) (w909249 p N q t M) *
        ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
            w401937 N q t + 1) (a b) * ((M : WittVector p
                (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1)) ^ w362988 N q t *
          ∑ l, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
              w295913 N q d × Fin d => w401937 N q t + 1) (σ i (B g k l)) * w317477 p
                      (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (w295913.y b l, i) -
            w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                    (w295913.u g k, i) ^ w362988 N q t * w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
                        (w080701.w702044 p) (w295913.y' g k b, i))) := by
  have w686919 : WittVector.truncate (w401937 N q t + 1) (w413976 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a j) =
      WittVector.truncate (w401937 N q t + 1)
        (∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
            w401937 N q t + 1) (w634090 p N q d σ B i g j k * w909249 p N q t M) *
          ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
              w295913 N q d × Fin d => w401937 N q t + 1) (a b) * w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂
                      (w401937 N q t + 1) (w261161 N q d g k b, i)) := by
    simp only [w413976, w011266, w300491.map, AlgHom.toRingHom_eq_coe, map_sum, map_mul, w506877,
      MvPolynomial.algebraMap_eq, w717444]
  have w694113 : (∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
      w295913 N q d × Fin d => w401937 N q t + 1) (w634090 p N q d σ B i g j k * w909249 p N q t M) *
      ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
          w401937 N q t + 1) (a b) * w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1)
              (w261161 N q d g k b, i)) = ∑ k,
                  WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
                      w295913 N q d × Fin d => w401937 N q t + 1)
                              (w634090 p N q d σ B i g j k) * WittVector.map
                              (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
                                  w401937 N q t + 1) (w909249 p N q t M) *
        ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
            w401937 N q t + 1) (a b) * ((M : WittVector p
                (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1)) ^ w362988 N q t *
          ∑ l, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
              w295913 N q d × Fin d => w401937 N q t + 1) (σ i (B g k l)) * w317477 p
                      (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (w295913.y b l, i) -
            w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                    (w295913.u g k, i) ^ w362988 N q t * w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
                        (w080701.w702044 p) (w295913.y' g k b, i)) := by
    simp only [map_mul, w899339]
  rw [w686919, w694113]

theorem w819016 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (hM : ¬ (p : ℤ) ∣ M) (w557112 : ∀ i f, (σ i (B f).det).coeff 0 ≠ 0) (i : Fin d) (g : Fin q)
    (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (j : Fin N) :
    WittVector.truncate (w401937 N q t + 1) (w946235 p N q d (w401937 N q t + 1) i a j) =
      WittVector.truncate (w401937 N q t + 1)
        ((w545571 p N q d t σ B M i g a + w413976 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a) j) := by
  have w646646 : (M : WittVector p (w080701.w702044 p)).coeff 0 ≠ 0 := by
    have h : (M : WittVector p (w080701.w702044 p)).coeff 0 = (M : w080701.w702044 p) :=
      map_intCast (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)) M
    rw [h]
    exact fun h0 => hM ((CharP.intCast_eq_zero_iff (w080701.w702044 p) p M).1 h0)
  have hm : WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
      w401937 N q t + 1) (w909249 p N q t M) * (M : WittVector p
          (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1)) ^ w362988 N q t = 1 := by
    have h1 : w909249 p N q t M * (M : WittVector p (w080701.w702044 p)) ^ w362988 N q t = 1 :=
      Ring.inverse_mul_cancel _ ((WittVector.isUnit_of_coeff_zero_ne_zero _ w646646).pow _)
    have h2 := congrArg (WittVector.map (p := p)
        (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1)) h1
    rwa [map_mul, map_pow, map_intCast, map_one] at h2
  have w690522 : ∀ l, ∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
      w295913 N q d × Fin d => w401937 N q t + 1) (w634090 p N q d σ B i g j k) * WittVector.map
              (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
                  (σ i (B g k l)) = if j = l then 1 else 0 := by
    intro l
    have hinv : w634090 p N q d σ B i g * (B g).map (σ i) = 1 :=
      Matrix.nonsing_inv_mul _ (w963925 p N q d σ B w557112 i g)
    have h := congrArg (fun A => WittVector.map
        (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
            (A j l)) hinv
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, map_sum, map_mul] at h
    rw [h]
    split_ifs <;> simp
  have key : w946235 p N q d (w401937 N q t + 1) i a j =
      (∑ k, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
          w401937 N q t + 1) (w634090 p N q d σ B i g j k) *
        (w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
            (w295913.u g k, i) ^ w362988 N q t *
          ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
              w295913 N q d × Fin d => w401937 N q t + 1) (w909249 p N q t M) * WittVector.map
                      (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
                          w401937 N q t + 1) (a b) * w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
                              (w080701.w702044 p) (w295913.y' g k b, i))) +
                                  (∑ k, WittVector.map
                                      (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
                                          w295913 N q d × Fin d =>
                                                  w401937 N q t + 1)
                                                      (w634090 p N q d σ B i g j k) * WittVector.map
                                                      (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
                                                          w295913 N q d × Fin d =>
                                                                  w401937 N q t + 1) (w909249 p N q t M) *
        ∑ b, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
            w401937 N q t + 1) (a b) * ((M : WittVector p
                (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1)) ^ w362988 N q t *
          ∑ l, WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
              w295913 N q d × Fin d => w401937 N q t + 1) (σ i (B g k l)) * w317477 p
                      (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (w295913.y b l, i) -
            w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                    (w295913.u g k, i) ^ w362988 N q t * w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
                        (w080701.w702044 p) (w295913.y' g k b, i))) := by
    simp only [w946235]
    exact w267056 (fun k => WittVector.map
        (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1)
            (w634090 p N q d σ B i g j k)) (fun k l =>
                WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
                    w295913 N q d × Fin d => w401937 N q t + 1) (σ i (B g k l)))
      (WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d =>
          w401937 N q t + 1) (w909249 p N q t M)) ((M :
              WittVector p (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1)) ^ w362988 N q
                  t) (fun k => w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                      (w295913.u g k, i) ^ w362988 N q t)
      (fun b => WittVector.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) fun _ :
          w295913 N q d × Fin d => w401937 N q t + 1) (a b))
                  (fun b l => w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                      (w295913.y b l, i)) (fun k b =>
                          w317477 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
                                  (w295913.y' g k b, i)) j hm w690522
  rw [key, Pi.add_apply, map_add, map_add, w985815, w389598]

private theorem w558626 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (k : Fin N) (b : Fin (N - 1)) :
    w548559.w265716 (w100584 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) (w401937 N q t + 1)
      Finset.univ) ((w362988 N q t + 1 : ℕ) : ℤ) (w401937 N q t)
      (w671138 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ (w401937 N q t + 1) (w261161 N q d g k b, i)) := by
  rw [w899339, sub_eq_add_neg]
  have hM' : w548559.w265716 (w100584 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
      (w401937 N q t + 1) Finset.univ) 0 (w401937 N q t)
      (M : WittVector p (v129527 (w080701.w702044 p) fun _ : w295913 N q d × Fin d => w401937 N q t + 1)) := by
    rw [← map_intCast (WittVector.map (p := p) (C : w080701.w702044 p →+* v129527 (w080701.w702044 p)
      fun _ : w295913 N q d × Fin d => w401937 N q t + 1)) M]
    exact w319913 _ (fun c => w548559.w789809 _ c) _ _
  have h1 := (hM'.pow (w362988 N q t)).mul (w650195 _ (fun c => w548559.w789809 _ c)
    (fun l => σ i (B g k l)) _ fun l => w008981 (p := p) (K := w080701.w702044 p)
        (ι := w295913 N q d × Fin d) (w401937 N q t) (w295913.y b l, i))
  have h2 := ((w008981 (p := p) (K := w080701.w702044 p) (ι := w295913 N q d × Fin d) (w401937 N q t)
      (w295913.u g k, i)).pow (w362988 N q t)).mul
    (w008981 (p := p) (K := w080701.w702044 p) (ι := w295913 N q d × Fin d) (w401937 N q t)
        (w295913.y' g k b, i))
  refine (h1.mono w270500.w994173 ?_).add (h2.mono w270500.w994173 ?_).v480196
  · push_cast
    omega
  · push_cast
    omega

theorem w538999 (σ : Fin d → (R →+* WittVector p (w080701.w702044 p)))
    (B : Fin q → Matrix (Fin N) (Fin N) R) (w546357 : Fin d → Fin q) (M M₀ : ℤ) (w403562 : ℕ) (j₁ j₂ : Fin N)
    (i : Fin d)
    (g : Fin q) (a : Fin (N - 1) → WittVector p (w080701.w702044 p)) (j : Fin N) {l : ℕ}
    (hl : l < w401937 N q t + 1) :
    (w413976 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a j).coeff l ∈
      w271546 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p) 1
        ((w362988 N q t + 1) * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (w401937 N q t + 1))) := by
  have hz : w548559.w265716 (w100584 p (fun _ : w295913 N q d × Fin d => w401937 N q t + 1) (w080701.w702044 p)
      (w401937 N q t + 1) Finset.univ) ((w362988 N q t + 1 : ℕ) : ℤ) (w401937 N q t)
      (w413976 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g a j) := by
    simp only [w413976, w011266, w300491.map, AlgHom.toRingHom_eq_coe, w150309]
    exact w650195 _ (fun c => w548559.w789809 _ c) _ _ fun k =>
      w650195 _ (fun c => w548559.w789809 _ c) a _ fun b =>
        w279083 _ _ _ (w558626 p N q d t σ B w546357 M M₀ w403562 j₁ j₂ i g k b)
  have h := w159335 hz hl
  push_cast at h
  exact h
end Points

end w403962.w560503.w338905
