import P.M22463
import P.M38878

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w568198 w927159 w183838 w562748 v931748 w049056 w067364 w737806 w811319)

def w913864 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (N : ℕ)
  (F : v129527 (w080701.w702044 p) (fun _ : w056039 ι Unit s => n)), F ∈ w067364 p (w080701.w702044 p) n k τ N →
  ∀ (x : w056039 ι Unit s → v608917 p) (c : w080701.w702044 p),
    ev (w080701.w702044 p) _ (fun l => WittVector.teichmuller p (c ^ w562748 n k τ l) * x l) F =
        c ^ N * ev (w080701.w702044 p) _ x F

def w082398 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ)
    [Fact p.Prime] (E : ℕ)
  (F : v129527 (w080701.w702044 p) (fun _ : w056039 ι Unit s => n)) (x : w056039 ι Unit s → v608917 p),
      (x w568198).coeff 0 = 1 →
    ev (w080701.w702044 p) _ x (v931748 p (w080701.w702044 p) n k hn τ E F) = ev (w080701.w702044 p) _ x F

def w915049 : Prop := ∀ (ι : Type) (s n k : ℕ) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime]
  (P : v129527 (w080701.w702044 p) (fun _ : ι => n)) (x : w056039 ι Unit s → v608917 p) (v : v608917 p), 0 < n →
    (x w568198).coeff 0 = 1 → v * x w568198 = 1 →
    ev (w080701.w702044 p) _ x (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P) =
      ev (w080701.w702044 p) _ (fun l => v ^ w927159 n k τ l * x (Sum.inl l)) P

def w158493 : Prop := ∀ (ι : Type) (s n k : ℕ) (hn : 0 < n) (τ : ι → ℝ) (p : ℕ) [Fact p.Prime] (E : ℕ)
  (P : v129527 (w080701.w702044 p) (fun _ : ι => n)),
  w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P ∈ w271546 p _ (w080701.w702044 p) (w183838 n k τ) E →
  ∀ (m : v608917 p) (z' : w056039 ι Unit s → v608917 p), m * z' w568198 = 1 →
    ev (w080701.w702044 p) _ z' (v931748 p (w080701.w702044 p) n k hn τ E
        (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P)) = 0 →
    ev (w080701.w702044 p) _ (fun l => m ^ w927159 n k τ l * z' (Sum.inl l)) P = 0

def w838271 : Prop := w737806 → w811319 → w913864 → w082398 → w915049 → w158493

end w439130.w906888.w735106

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w927159 w093005 w885182 w029735 w232697 w451514 w183838 v931748 w049056 w067364 w737806 w811319 w161995
  w482709 w665140
  w438915 w892533 w768393 w754557 w858058)

section
variable (p : ℕ) [Fact p.Prime] {ι κ : Type} (n : ℕ)
def w754248 (ρ : κ → MvPolynomial ι (v608917 p)) : w300491 p κ (v129527 (w080701.w702044 p) fun _ : ι => n) :=
  fun i => eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i)
def w171754 (u : ℕ → ι) (g : ℕ → ℕ) : ℕ → Unit → v129527 (w080701.w702044 p) fun _ : ι => n :=
  fun j _ => w199037 p _ _ (X (u j)) ^ g j
end

def w574440 {ι κ : Type} (n k : ℕ) (τ : ι → ℝ) {R : Type} [CommSemiring R] (ρ : κ → MvPolynomial ι R)
    (E : κ → ℕ) : Prop :=
  ∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a ∈ (ρ i).support, Finsupp.weight (w927159 n k τ) a ≤ E i) ∧ E i ≤
      (n + 1) * k ^ 3

def w476260 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤
    k → s ≤ k →
  ∀ (τ : ι → ℝ) (γ : ℕ → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime]
      (ρ : κ → MvPolynomial ι (v608917 p))
    (E : κ → ℕ), (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
        (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
    w574440 n k τ ρ E →
  ∀ i < s, ∀ P ∈ w949381.w707803 p n k (w754248 p n ρ) τ γ (w171754 p n u g) i,
    w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P ∈ w271546 p _ (w080701.w702044 p) (w183838 n k τ)
        (w665140 n k γ i) ∧
    v931748 p (w080701.w702044 p) n k hn τ (w665140 n k γ i)
        (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P) ∈
      null p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u)) (w716883 n k τ u) (w451514 k γ)
        (w171754 p n (w829441 s) g) (i + 1)

def w978104 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n) (τ : ι → ℝ)
    (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (v608917 p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (w927159 n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (WittVector.map (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ).toRingHom
      (w754248 p n ρ i)).coeff j =
    (w892533 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) n (E i) *
      eval₂ (WittVector.map C) (w768393 p (w080701.w702044 p) n)
          (w195741 (s := s) (w927159 n k τ) (E i) (ρ i))).coeff j ∧
  w754557 (w080701.w702044 p) n hn ((w754248 p n (w126728 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j) =
    (eval₂ (WittVector.map C) (w768393 p (w080701.w702044 p) n)
        (w195741 (s := s) (w927159 n k τ) (E i) (ρ i))).coeff j

def w982419 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι)
  (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (v608917 p)) (E : κ → ℕ),
  (∀ i, ∀ a ∈ (ρ i).support, Finsupp.weight (w927159 n k τ) a ≤ E i) → ∀ (i : κ), ∀ j < n,
  (w754248 p n (w126728 (s := s) n k τ E ρ u) (Sum.inl i)).coeff j ∈ w067364 p (w080701.w702044 p) n k τ
      (E i * p ^ j)

def w421625 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (v608917 p)) (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → w574440 n k τ ρ E →
  ∀ c ∈ w783971 p (w080701.w702044 p) n k (w754248 p n ρ), ∀ A ∈ w271546 p _ (w080701.w702044 p) 1 k,
    w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ (c * A) ∈ w271546 p _ (w080701.w702044 p)
        (w183838 n k τ) (w438915 n k) ∧
    v931748 p (w080701.w702044 p) n k hn τ (w438915 n k)
        (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ (c * A)) ∈
      w783971 p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u)) * w271546 p _ (w080701.w702044 p) 1
          (2 * (w438915 n k : ℝ))

def w594122 : Prop := w737806 → w811319 → w161995 → w482709 → w978104 → w982419 →
    w421625

def w511561 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ)
    (hn : 0 < n), n ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (g : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (v608917 p))
      (E : κ → ℕ),
    (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
  ∀ j < s, g j ≤ k → ∀ A ∈ w271546 p _ (w080701.w702044 p) 1 k,
    w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ (w171754 p n u g j () * A) ∈
      w271546 p _ (w080701.w702044 p) (w183838 n k τ) (w438915 n k) ∧
    v931748 p (w080701.w702044 p) n k hn τ (w438915 n k)
        (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ (w171754 p n u g j () * A)) ∈
      (Submodule.span _ {w171754 p n (w829441 (ι := ι) s) g j ()} ⊔
        w783971 p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u))) * w271546 p _
            (w080701.w702044 p) 1 (2 * (w438915 n k : ℝ))

def w654932 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (hn : 0 < n), 1 ≤ k →
  ∀ (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime] (ρ : κ → MvPolynomial ι (v608917 p)) (E : κ → ℕ)
      (j : Fin s),
  ((w754248 p n (w126728 n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) ∈
      w783971 p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u)) ∧
  ∀ a G : ℕ, ∃ α β γ : v129527 (w080701.w702044 p) (fun _ : w056039 ι Unit s => n),
    α ∈ w271546 p _ _ 1 (2 * (a + G)) ∧ β ∈ w271546 p _ _ 1 (2 * (a + G)) ∧ γ ∈ w271546 p _ _ 1 (2 * (a + G)) ∧
    1 = w858058 p _ n hn ^ a * α + w199037 p _ _ (X (w147868 j () 0)) ^ G * β +
      ((w754248 p n (w126728 n k τ E ρ u) (Sum.inr ((j, ()), 1))).coeff 0) ^ p ^ (n - 1) * γ

def w723055 : Prop := ∀ (ι : Type) (n s k : ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ),
    0 < n → n ≤ k →
  (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) → (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j ≤ (k : ℝ) ^ 2 / 4) →
  (∀ l, (w927159 n k τ l : ℝ) ≤ w582906 n k * τ l + 1 ∧ w927159 n k τ l ≤ (n + 1) * k ^ 2) ∧
  (∀ i < s, (w582906 n k : ℝ) * γ i + n * k ≤ w665140 n k γ i ∧ n * k + w665140 n k γ i ≤ w438915 n k ∧
      w029735 n k * w665140 n k γ i ≤ w451514 k γ i) ∧
  4 * w438915 n k + 2 * k ≤ w093005 k

def w201212 : Prop := w737806 → w811319 → w421625 → w511561 → w654932 → w723055 → w476260

def w827254 : Prop := w476260 → w158493 → w158038

end w439130.w906888.w735106

end

end

noncomputable section
namespace w439130.w906888.w735106
open w439130.E.w735106 (w737806 w811319 w161995 w482709)

theorem w073078 (hH : w737806) (hΦ : w811319) (hB : w161995) (hW : w482709) (w586463 : w978104)
    (w051453 : w982419)
    (hRT : w594122) (w790002 : w511561) (w604812 : w654932) (hN : w723055) (hC : w201212)
    (hSc : w913864)
    (w313416 : w082398) (w312687 : w915049) (hE : w838271) (w458523 : w827254) : w158038 :=
  w458523 (hC hH hΦ (hRT hH hΦ hB hW w586463 w051453) w790002 w604812 hN) (hE hH hΦ hSc w313416 w312687)

end w439130.w906888.w735106

end

namespace w439130.w906888.w735106
open w357961

theorem w678458 : w644991 := by
  intro p _ q hq
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  rw [CharP.cast_eq_zero_iff (w080701.w702044 p) p] at h
  exact (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hq.symm h

end w439130.w906888.w735106

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w562748 w544844 w067364)

variable {ι : Type} {s n : ℕ} {p : ℕ} [Fact p.Prime]

private theorem w600936 (k : ℕ) (τ : ι → ℝ) (x : w056039 ι Unit s → v608917 p)
    (c : w080701.w702044 p) (l : w056039 ι Unit s) (j : ℕ) :
    (WittVector.teichmuller p (c ^ w562748 n k τ l) * x l).coeff j =
        c ^ (w562748 n k τ l * p ^ j) * (x l).coeff j := by
  rw [w548559.w704070, ← pow_mul]

private theorem w038353 (k : ℕ) (τ : ι → ℝ) (x : w056039 ι Unit s → v608917 p)
    (c : w080701.w702044 p)
    (a : v174850 (fun _ : w056039 ι Unit s => n)) (r : w080701.w702044 p) :
    ev (w080701.w702044 p) (fun _ : w056039 ι Unit s => n)
        (fun l => WittVector.teichmuller p (c ^ w562748 n k τ l) * x l) (monomial a r) =
      c ^ w544844 p n k τ a * ev (w080701.w702044 p) (fun _ : w056039 ι Unit s => n) x (monomial a r) := by
  simp only [ev, aeval_monomial, w600936, mul_pow, Finsupp.prod_mul]
  have hw : (a.prod fun v e => (c ^ (w562748 n k τ v.1.1 * p ^ v.1.2)) ^ e) = c ^ w544844 p n k τ a := by
    simp only [w439130.E.w735106.w544844, Finsupp.prod, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Finset.sum_congr rfl fun v _ => by simp [mul_comm]
  rw [hw]
  ring

theorem w544448 : w913864 := by
  intro ι s n k τ p _ N F hF x c
  have hsupp : ∀ a ∈ F.support, w544844 p n k τ a = N := fun a ha =>
    ((mem_restrictSupport_iff _).mp hF) ha
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [w038353, hsupp a ha]

end w439130.w906888.w735106

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w568198 v356603)

private theorem w859697 {ι : Type} {s n : ℕ} (hn : 0 < n) {p : ℕ} [Fact p.Prime]
    (x : w056039 ι Unit s → v608917 p) (hx : (x w568198).coeff 0 = 1) (b : v174850 (fun _ : w056039 ι Unit s => n))
    (e : ℕ) :
    ((b + Finsupp.single (v356603 n hn) e).prod fun (i : v973332 (fun _ : w056039 ι Unit s => n)) (k : ℕ) =>
        (x i.1.1).coeff i.1.2 ^ k) =
      b.prod fun (i : v973332 (fun _ : w056039 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k := by
  have hs := Finsupp.prod_single_index (a := v356603 n hn) (b := e) (pow_zero ((x w568198).coeff 0))
    (h := fun (i : v973332 (fun _ : w056039 ι Unit s => n)) (k : ℕ) => (x i.1.1).coeff i.1.2 ^ k)
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  have h1 : (x (v356603 (ι := ι) (φ := Unit) (s := s) n hn).1.1).coeff
      (v356603 (ι := ι) (φ := Unit) (s := s) n hn).1.2 = 1 := hx
  erw [hs, h1, one_pow, mul_one]

theorem w038044 : w082398 := by
  intro ι s n k hn τ p _ E F x hx
  show ev _ _ x (∑ a ∈ F.support, monomial (a + Finsupp.single (v356603 n hn) _) (F.coeff a)) = _
  conv_rhs => rw [F.as_sum]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ev, aeval_monomial]
  congr 1
  exact w859697 hn x hx a _

end w439130.w906888.w735106

end

end

noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w568198 w927159 w892533 w049056 w866424 w521259 w509455)

theorem w102995 : w915049 := by
  intro ι s n k τ p _ P x v _ hx w573381
  rw [show w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P =
      ev (w080701.w702044 p) (fun _ : ι => n)
          (fun l => w317477 p (fun _ : w056039 ι Unit s => n) (w080701.w702044 p) (Sum.inl l) *
        w892533 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) n (w927159 n k τ l)) P from rfl, w866424]
  refine w521259 (fun l => ?_) P
  obtain ⟨b, hb1, hb2⟩ := w509455 (n := n) k τ x hx l
  have hinv : WittVector.truncate n v ^ w927159 n k τ l * WittVector.truncate n
      (x w568198) ^ w927159 n k τ l = 1 := by
    rw [← mul_pow, ← map_mul, w573381, map_one, one_pow]
  have hb : b = WittVector.truncate n v ^ w927159 n k τ l := by
    calc b = (WittVector.truncate n v ^ w927159 n k τ l * WittVector.truncate n
          (x w568198) ^ w927159 n k τ l) * b := by
          rw [hinv, one_mul]
      _ = WittVector.truncate n v ^ w927159 n k τ l := by rw [mul_assoc, hb2, mul_one]
  change WittVector.truncate n (WittVector.map _ _) = _
  rw [hb1, hb, map_mul, map_pow, mul_comm]

end w439130.w906888.w735106

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial
open w439130.E.w735106 (w056039 w568198 w927159 w183838 w562748 v931748 w904492 w049056 w067364 v356603)

namespace w838271

variable {ι : Type} {s n k : ℕ} {p : ℕ} [Fact p.Prime]

theorem w919870 (hn : 0 < n) (τ : ι → ℝ) (E : ℕ) (a : v174850 (fun _ : w056039 ι Unit s => n))
    (h : v957260 p (w183838 n k τ) a ≤ E) : w439130.E.w735106.w544844 p n k τ a ≤ p ^ (n - 1) * E := by
  have hom : ∀ t : w056039 ι Unit s, w183838 n k τ t = (w562748 n k τ t : ℝ) := by
    intro t
    rcases t with l | _ | _ <;> simp [w183838, w562748]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have key : (w439130.E.w735106.w544844 p (m + 1) k τ a : ℝ) = (p : ℝ) ^ m * v957260 p (w183838 (m + 1) k τ) a := by
    simp only [w439130.E.w735106.w544844, v957260, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, nsmul_eq_mul,
        Nat.cast_sum,
      Nat.cast_mul, Nat.cast_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hom, w269440]
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    field_simp
    ring
  have h' : (w439130.E.w735106.w544844 p (m + 1) k τ a : ℝ) ≤ ((p ^ m * E : ℕ) : ℝ) := by
    rw [key]
    push_cast
    exact mul_le_mul_of_nonneg_left h (by positivity)
  simpa using (by exact_mod_cast h' : w439130.E.w735106.w544844 p (m + 1) k τ a ≤ p ^ m * E)

theorem w986761 (hn : 0 < n) (τ : ι → ℝ) (N : ℕ)
    (F : v129527 (w080701.w702044 p) (fun _ : w056039 ι Unit s => n))
    (hF : ∀ a ∈ F.support, w439130.E.w735106.w544844 p n k τ a ≤ N) :
    w904492 p (w080701.w702044 p) n k hn τ N F ∈ w067364 p (w080701.w702044 p) n k τ N := by
  refine Submodule.sum_mem _ fun a ha => ?_
  refine (MvPolynomial.mem_restrictSupport_iff _).2 fun b hb => ?_
  obtain rfl := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
  show w439130.E.w735106.w544844 p n k τ _ = N
  have h1 : w439130.E.w735106.w544844 p n k τ (Finsupp.single (v356603 (ι := ι) (φ := Unit) (s := s) n hn)
      (N - w439130.E.w735106.w544844 p n k τ a)) =
      N - w439130.E.w735106.w544844 p n k τ a := by
    show Finsupp.weight (fun v : v973332 (fun _ : w056039 ι Unit s => n) => w562748 n k τ v.1.1 * p ^ v.1.2)
      (Finsupp.single _ _) = _
    rw [Finsupp.weight_single, smul_eq_mul]
    show _ * (1 * p ^ 0) = _
    rw [pow_zero, mul_one, mul_one]
  have h2 := hF a ha
  rw [show w439130.E.w735106.w544844 p n k τ (a + _) =
      w439130.E.w735106.w544844 p n k τ a + w439130.E.w735106.w544844 p n k τ _ from map_add _ _ _, h1]
  omega

end w838271

open w838271 in
theorem w381873 : w838271 := by
  intro _ _ w335322 w606282 w312687 ι s n k hn τ p _ E P hP m z' w917482 w579418
  set c : w080701.w702044 p := (z' w568198).coeff 0 with w839225
  have w171211 : m.coeff 0 * c = 1 := by
    rw [w839225, ← WittVector.mul_coeff_zero, w917482, WittVector.one_coeff_zero]
  have hc : c ≠ 0 := by
    rintro h
    rw [h, mul_zero] at w171211
    exact zero_ne_one w171211
  have hcc : WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  set x : w056039 ι Unit s → v608917 p := fun l =>
      WittVector.teichmuller p (c⁻¹ ^ w562748 n k τ l) * z' l with hx
  have hxt : (x w568198).coeff 0 = 1 := by
    simp only [hx, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    rw [show w562748 n k τ (w568198 : w056039 ι Unit s) = 1 from rfl, pow_one, ← w839225, inv_mul_cancel₀ hc]
  have hW := w986761 (k := k) hn τ (p ^ (n - 1) * E)
    (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P)
    fun a ha => w919870 hn τ E a (((Finsupp.mem_supported (w080701.w702044 p) _).mp hP) ha)
  have h1 := w335322 ι s n k τ p _ _ hW z' c⁻¹
  have h0 : ev (w080701.w702044 p) _ z' (w904492 p (w080701.w702044 p) n k hn τ (p ^ (n - 1) * E)
      (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P)) = 0 := w579418
  rw [h0, mul_zero] at h1
  have h2 : ev (w080701.w702044 p) _ x (w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ P) = 0 := by
    rw [← w606282 ι s n k hn τ p E _ x hxt]
    exact h1
  have w573381 : (WittVector.teichmuller p c * m) * x w568198 = 1 := by
    simp only [hx]
    rw [show w562748 n k τ (w568198 : w056039 ι Unit s) = 1 from rfl, pow_one,
      show WittVector.teichmuller p c * m * (WittVector.teichmuller p c⁻¹ * z' w568198) =
        (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) * (m * z' w568198) by
          ring, hcc, w917482, one_mul]
  rw [w312687 ι s n k τ p P x _ hn hxt w573381] at h2
  refine Eq.trans ?_ h2
  refine congrArg (fun y => ev (w080701.w702044 p) _ y P) (funext fun l => ?_)
  simp only [hx]
  rw [show w562748 n k τ (Sum.inl l : w056039 ι Unit s) = w927159 n k τ l from rfl, map_pow,
    show (WittVector.teichmuller p c * m) ^ w927159 n k τ l *
        (WittVector.teichmuller p c⁻¹ ^ w927159 n k τ l * z' (Sum.inl l)) =
      (WittVector.teichmuller p c * WittVector.teichmuller p c⁻¹) ^ w927159 n k τ l *
        (m ^ w927159 n k τ l * z' (Sum.inl l)) by ring, hcc, one_pow, one_mul]

end w439130.w906888.w735106

end

end
