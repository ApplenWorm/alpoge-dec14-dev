module
public import P.M04309

@[expose] public section

noncomputable section
namespace w439130.v447140
open w357961 w357961.w560388.w846893 MvPolynomial

private theorem w844290 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] {n : ℕ} {Q : v129527 K (fun _ : ι => n)} {x : ℕ}
    (h : Q ∈ (w100584 p (fun _ : ι => n) K n Finset.univ).F x) :
    Q ∈ w271546 p (fun _ : ι => n) K 1 ((x : ℝ) * p / (p : ℝ) ^ n) := by
  refine w606670.2 fun a ha => ?_
  have h1 := (w548559.w731466.1 h) a ha
  rw [w548559.w891024 (w := w544844 p n (Finset.univ : Finset ι))] at h1
  have h2 : (Finsupp.weight (w544844 p n (Finset.univ : Finset ι)) a : ℝ) ≤ x := by exact_mod_cast h1
  have h3 := w965482 (p := p) (dep := fun _ : ι => n) (n := n) (fun _ => le_rfl) Finset.univ a
  have hi : w502878 (Finset.univ : Finset ι) = 1 := by funext l; simp [w502878]
  rw [hi] at h3
  have hp : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hp0 : (0 : ℝ) ≤ p := by positivity
  rw [le_div_iff₀ hp, ← h3]
  exact mul_le_mul_of_nonneg_right h2 hp0

private theorem w008981 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l : ι) (i : ℕ) :
    w548559.w265716 (w100584 p (fun _ : ι => n) K n Finset.univ) 1 i (w317477 p (fun _ : ι => n) K l) := by
  have h := w278581 (p := p) (dep := fun _ : ι => n) (K := K) (n := n) Finset.univ l i
  simpa using h

theorem w868139 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type}
    [CommRing K] (n : ℕ) (l l' : ι) (e i : ℕ) :
    ((w317477 p (fun _ : ι => n) K l) ^ e * w317477 p (fun _ : ι => n) K l').coeff i ∈
      w271546 p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hx := (((w008981 (K := K) (p := p) n l i).pow e).mul (w008981 (K := K) (p := p) n l' i)) i le_rfl
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert w844290 hx using 2
  push_cast; ring

theorem w775795 {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Type} [CommRing K] (n : ℕ) (l₀ l l' : ι) (e i : ℕ) :
    (w317477 p (fun _ : ι => n) K l₀ - (w317477 p (fun _ : ι => n) K l) ^ e * w317477 p (fun _ : ι => n) K l').coeff i ∈
      w271546 p (fun _ : ι => n) K 1 (((e : ℝ) + 1) * (p : ℝ) ^ (i + 1) / (p : ℝ) ^ n) := by
  have hW := ((w008981 (K := K) (p := p) n l i).pow e).mul (w008981 (K := K) (p := p) n l' i)
  have h0 := (w008981 (K := K) (p := p) n l₀ i).mono (w548559.w957124 _)
    (show (1 : ℤ) ≤ (e : ℤ) * 1 + 1 by omega)
  have hx := (h0.add hW.v480196) i le_rfl
  rw [← sub_eq_add_neg] at hx
  have he : ((e : ℤ) * 1 + 1) * (p : ℤ) ^ i = (((e + 1) * p ^ i : ℕ) : ℤ) := by push_cast; ring
  rw [he] at hx
  convert w844290 hx using 2
  push_cast; ring

theorem w590635 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l) {a : v174850 dep} {Q : v129527 K dep} {γ : ℝ}
    (h : monomial a 1 * Q ∈ w271546 p dep K ω γ) : Q ∈ w271546 p dep K ω γ := by
  refine w606670.2 fun b hb => ?_
  have hab : a + b ∈ (monomial a 1 * Q).support := by
    rw [mem_support_iff, coeff_monomial_mul, one_mul]
    exact mem_support_iff.1 hb
  have h1 := w606670.1 h _ hab
  rw [w763942 (p := p)] at h1
  linarith [w073840 (p := p) hω a]

end w439130.v447140
