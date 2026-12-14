module
public import P.M40439
public import P.M10997

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private theorem w367972 (p : ℕ) :
    w899367 p 0 (fun _ => (1 : ℂ)) fun n => if n = 0 then 1 else 0 := by
  refine ⟨mdifferentiable_const, fun τ => ?_⟩
  convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
  · funext n
    split_ifs with hn <;> simp [hn]
  · simp

private theorem w899367.v749812 {p B : ℕ} {f : ℍ → ℂ} {φ : ℕ → ℂ}
    (hf : w899367 p B f φ) (c : ℂ) :
    w899367 p B (fun τ => f τ - c) fun n => φ n - if n = B then c else 0 := by
  refine ⟨hf.1.sub mdifferentiable_const, fun τ => ?_⟩
  have hc : HasSum (fun n => (if n = B then c else 0) * Function.Periodic.qParam p τ ^ n)
      (Function.Periodic.qParam p τ ^ B * c) := by
    convert hasSum_ite_eq B (c * Function.Periodic.qParam p τ ^ B) using 1
    · funext n
      split_ifs with hn <;> simp [hn]
    · ring
  convert (hf.2 τ).sub hc using 1
  · funext n
    ring
  · ring

private theorem w899367.mul {p a b : ℕ} {f g : ℍ → ℂ} {φ ψ : ℕ → ℂ}
    (hf : w899367 p a f φ) (hg : w899367 p b g ψ) :
    w899367 p (a + b) (fun τ => f τ * g τ)
      fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, φ x.1 * ψ x.2 := by
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  convert ModularForm.w358625 (hf.2 τ) (hg.2 τ) using 1
  beta_reduce
  ring

private theorem w739899 (w445303 : w032589) {p : ℕ} [Fact p.Prime]
    (A : Subring ℂ) (hA : (w012249 p : Set ℂ) ⊆ A) {v : Fin 2 → ZMod p}
    (w573381 : v ≠ 0) {c : ℂ} (hc : c ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧
      w899367 p B (fun z => ((w258430 0 p : ℂ) * w709496 0 p v z - c) ^ μ) φ := by
  obtain ⟨β, hβ, w354342⟩ := w445303 0 p v w573381
  have h1 := w354342.v749812 c
  have w576147 : ∀ n, (β n - if n = p then c else 0) ∈ A := fun n =>
    A.sub_mem (hA (hβ n)) (by split_ifs; exacts [hc, A.zero_mem])
  induction μ with
  | zero =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using w367972 p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | succ k ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih
    refine ⟨B + p, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      φ x.1 * (β x.2 - if x.2 = p then c else 0),
      fun n => A.sum_mem fun x _ => A.mul_mem (hφ _) (w576147 _), ?_⟩
    simpa only [pow_succ] using h.mul h1

theorem w762254 (w445303 : w032589) {p : ℕ} [Fact p.Prime] (A : Subring ℂ)
    (hA : (w012249 p : Set ℂ) ⊆ A) {ι : Type} (s : Finset ι) (v : ι → Fin 2 → ZMod p)
    (w573381 : ∀ i ∈ s, v i ≠ 0) (c : ι → ℂ) (hc : ∀ i ∈ s, c i ∈ A) (μ : ℕ) :
    ∃ (B : ℕ) (φ : ℕ → ℂ), (∀ n, φ n ∈ A) ∧
      w899367 p B (fun z => ∏ i ∈ s, ((w258430 0 p : ℂ) * w709496 0 p (v i) z - c i) ^ μ) φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, fun n => if n = 0 then 1 else 0, fun n => ?_, by simpa using w367972 p⟩
    dsimp only
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  | insert i s hi ih =>
    obtain ⟨B, φ, hφ, h⟩ := ih (fun j hj => w573381 j (Finset.mem_insert_of_mem hj))
      (fun j hj => hc j (Finset.mem_insert_of_mem hj))
    obtain ⟨B', ψ, hψ, h'⟩ := w739899 w445303 A hA
      (w573381 i (Finset.mem_insert_self i s)) (hc i (Finset.mem_insert_self i s)) μ
    refine ⟨B' + B, fun n => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, ψ x.1 * φ x.2,
      fun n => A.sum_mem fun x _ => A.mul_mem (hψ _) (hφ _), ?_⟩
    simpa only [Finset.prod_insert hi] using h'.mul h

end w387988
