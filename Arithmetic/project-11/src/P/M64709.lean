import P.M88134
import P.M81211
import P.M44118
import P.M14500
import Q.M31110
section

noncomputable section
namespace w403962.w560503
open w357961 w357961.w560388.w846893 MvPolynomial

section w206673
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w152753 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {n : ℕ}
    {x y : WittVector p A} (h : WittVector.truncate n x = WittVector.truncate n y) :
    WittVector.truncate n (WittVector.map f x) = WittVector.truncate n (WittVector.map f y) := by
  rw [w711854.w763967] at h ⊢
  intro j hj
  rw [WittVector.map_coeff, WittVector.map_coeff, h j hj]

theorem w717444 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z : w300491 p ι
    S) (l : ι) :
    WittVector.truncate n (WittVector.map (ev K (fun _ : ι => n) z : v129527 K (fun _ : ι => n) →+* S)
      (w317477 p (fun _ : ι => n) K l)) = WittVector.truncate n (z l) := by
  refine w711854.w763967.2 fun j hj => ?_
  rw [WittVector.map_coeff]
  show ev K (fun _ : ι => n) z ((w317477 p (fun _ : ι => n) K l).coeff j) = _
  rw [show (w317477 p (fun _ : ι => n) K l).coeff j = X (⟨(l, j), hj⟩ : v973332 fun _ : ι => n) from
      dif_pos hj]
  exact w695311 z _

theorem w506877 {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : w300491 p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep z : v129527 K dep →+* S) (WittVector.map (C : K →+* v129527 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff, WittVector.map_coeff, WittVector.map_coeff]
  exact aeval_C _ _

theorem w319913 {ι : Type} {dep : ι → ℕ} (Φ : w548559.w560912 (v129527 K dep)) (hΦ : ∀ c : K, C c ∈
    Φ.F 0) (m : ℕ)
    (c : WittVector p K) : w548559.w265716 Φ 0 m (WittVector.map (C : K →+* v129527 K dep) c) := fun j _ => by
  rw [WittVector.map_coeff, zero_mul]
  exact hΦ _

theorem w650195 {ι κ : Type} [Fintype κ] {dep : ι → ℕ} (Φ : w548559.w560912 (v129527 K dep))
    (hΦ : ∀ c : K, C c ∈ Φ.F 0) {γ : ℤ} {m : ℕ} (c : κ → WittVector p K) (w : κ → WittVector p (v129527
        K dep))
    (hw : ∀ b, w548559.w265716 Φ γ m (w b)) : w548559.w265716 Φ γ m (∑ b, WittVector.map (C : K →+* v129527 K dep) (c b)
        * w b) :=
  w548559.w265716.v078602 fun b _ => ((w319913 Φ hΦ m (c b)).mul (hw b)).v712382 (zero_add γ)

theorem w279083 {ι ι' : Type} {w103486 : ι' → ℕ} (Φ : w548559.w560912 (v129527 K w103486)) {γ : ℤ} {m :
    ℕ}
    (z : w300491 p ι (v129527 K w103486)) (l : ι) (h : w548559.w265716 Φ γ m (z l)) :
    w548559.w265716 Φ γ m (WittVector.map (ev K (fun _ : ι => m + 1) z : v129527 K (fun _ : ι => m + 1) →+* v129527 K
        w103486)
      (w317477 p (fun _ : ι => m + 1) K l)) := fun j hj => by
  rw [w711854.w763967.1 (w717444 (m + 1) z l) j (Nat.lt_succ_of_le hj)]
  exact h j hj

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w008981 (m : ℕ) (l : ι) :
    w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m (w317477 p (fun _ : ι => m + 1)
        K l) :=
  (w278581 (p := p) (dep := fun _ : ι => m + 1) (K := K) Finset.univ l m).v712382 (by simp)

omit [Fact p.Prime] in
theorem w864775 (m : ℕ) (l : ι) :
    w548559.w265716 (w548559.w178168 K fun v : v973332 (fun _ : ι => m + 1) => -(w544844 p (m + 1) Finset.univ v :
        ℤ)) (-1) m
      (w317477 p (fun _ : ι => m + 1) K l) := by
  intro j hj
  have hj' : j < m + 1 := Nat.lt_succ_of_le hj
  rw [show (w317477 p (fun _ : ι => m + 1) K l).coeff j = X (⟨(l, j), hj'⟩ : v973332 fun _ : ι => m + 1)
      from dif_pos hj']
  have h := w548559.w901833 (R := K) (fun v : v973332 (fun _ : ι => m + 1) => -(w544844 p (m + 1)
      Finset.univ v : ℤ))
    ⟨(l, j), hj'⟩
  have hw : (-(w544844 (dep := fun _ : ι => m + 1) p (m + 1) Finset.univ ⟨(l, j), hj'⟩ : ℤ)) = -1 * (p
      : ℤ) ^ j := by
    simp [w544844]
  rwa [hw] at h

theorem w433993 {m : ℕ} {P : v129527 K fun _ : ι => m + 1} {x : ℤ} {γ : ℝ}
    (hP : P ∈ (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F x) (hx : (x : ℝ) * p / (p :
        ℝ) ^ (m + 1) ≤ γ) :
    P ∈ w271546 p (fun _ : ι => m + 1) K 1 γ := by
  have h := w270500.w957321 (p := p) (fun _ => le_rfl) hP
  simp only [w270500.w263582] at h
  exact w606670.2 fun a ha => (w606670.1 h a ha).trans hx

theorem w159335 {m : ℕ} {z : WittVector p (v129527 K fun _ : ι => m + 1)} {c : ℕ}
    (hz : w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) (c : ℤ) m z) {l : ℕ} (hl :
        l < m + 1) :
    z.coeff l ∈ w271546 p (fun _ : ι => m + 1) K 1 (c * ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) :=
  w433993 (hz l (Nat.le_of_lt_succ hl)) (le_of_eq (by push_cast; ring))

theorem w108193 {m : ℕ} {z : WittVector p (v129527 K fun _ : ι => m + 1)}
    (hu : w548559.w265716 (w100584 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m z)
    (hd : w548559.w265716 (w548559.w178168 K fun v : v973332 (fun _ : ι => m + 1) => -(w544844 p (m + 1) Finset.univ v :
        ℤ)) (-1) m z)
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
  have hw : Finsupp.weight (w544844 p (m + 1) Finset.univ) a = p ^ l := le_antisymm (w860464 a ha) (h2' a
      ha)
  have h3 := w965482 (p := p) (dep := fun _ : ι => m + 1) (n := m + 1) (fun _ =>
      le_rfl) Finset.univ a
  simp only [w270500.w263582, hw] at h3
  push_cast at h3
  rw [eq_div_iff (by positivity), pow_succ]
  linear_combination (-1 : ℝ) * h3

end w206673
end w403962.w560503
