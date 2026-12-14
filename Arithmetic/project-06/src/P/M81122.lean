module
public import P.M04412
public import P.M67862
public import P.M34589
public import P.M23931

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
namespace w513652
open w357961.w560388.w846893 MvPolynomial w439130.V.v621234 w439130.V.v621234.w731818 w439130.V.v621234.Affine
open w439130.w966260.v542217 (w007973)
open w439130.w966260.w279396 (w727626)
open w439130.w966260.w451509 (w016447 w488105)

theorem w610707 {s n k κ : ℕ} (clear : w309416) (hn : 0 < n)
    (hκ : w727626 ((s + 1) * (n - 1)) (n * k) κ) (p : ℕ) [Fact p.Prime] (hp : κ + 2 * (s + 1) * n < p) (K : Type)
    [Field K] [CharP K p] [Infinite K] (Q : w007973 K n (Fin s)) (w307765 : Q ≠ 0) (w305288 : Q ∈ w271546 p _ K 1 k) :
    ∃ (m : ℕ) (J : Fin m → v174850 fun _ : Fin s => n) (A : Fin m → w007973 K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ κ + 2 * (s + 1) * n ∧ w199037 p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, v957260 p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ w271546 p _ K 1 (κ + 2 * (s + 1) * n : ℕ) := by
  classical
  obtain ⟨Qs, w442760, w005232⟩ := clear p K (Fin s) n k Q hn w305288
  have w901466 : ev K _ (w893768 p K s n) Qs = Q := by
    have h1 := w005232 (w007973 K n (Fin s)) 1 (w317477 p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, w323136] at h1
    exact h1
  have w601673 : Qs ≠ 0 := fun h => w307765 (by rw [← w901466, h, map_zero])
  obtain ⟨h, δ, w767044, hhom, w407098, w468990⟩ := hκ p (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s))
    (fun _ => n) Qs ((n * k : ℕ) : ℝ) (fun _ => hn) (by simp) w601673 w442760 le_rfl
  have w477261 := w202732 w442760 (w952297 (fun _ => hn) hhom) w468990
  obtain ⟨T, hT⟩ : ∃ T : Set (w007973 K n (Fin s)), T = {x | ∃ J : v174850 fun _ : Fin s => n,
      v957260 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ w271546 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} := ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : v174850 fun _ : Option (Fin s) => n, v957260 p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ w271546 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (w893768 p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : v957260 p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := w463160 (p := p) hn hI'
    obtain ⟨t, c, w354342, hc⟩ := w420143 (k := k) (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1)
      (Nat.succ_pos _) w005232 I (by push_cast at hw ⊢; linarith)
    rw [map_mul, w354342, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases w277847 : c J = 0
    · rw [w277847, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J w277847
    have hA' : A ∈ w271546 p _ K 1 (κ : ℝ) := w606670.2 fun a ha => (w606670.1 hA a ha).trans (by exact_mod_cast w407098)
    have h1 : c J ∈ w271546 p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := w420796 hn hcF (hJI.trans hw)
    have h2 := w294710 h1 (w678514 hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (w601685 hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (w893768 p K s n) A, w606670.2 fun a ha => (w606670.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (w893768 p K s n) (w199037 p (fun _ : Option (Fin s) => n) K h) ∈ Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (w893768 p K s n)).toLinearMap)).2 ?_ w477261
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [w182512 hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : v174850 fun _ : Fin s => n, v957260 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ w271546 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : w007973 K n (Fin s)) = A * D p K J Q := by
    intro i
    exact (g i).2
  choose J w513829 A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, w754557 K s h, w047917 hhom w767044,
    (w834474 hhom).trans (w407098.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨w513829 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

variable {G : ℕ → ℕ}

theorem v032406 (hG : w767388 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem w016201 (hG : w767388 G) (d b : ℕ) : b ≤ G^[d] b := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have := v032406 hG (G^[d] b)
    nlinarith

theorem w496146 (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ : ∃ d, j = d + i := ⟨j - i, by omega⟩
  rw [Function.iterate_add_apply]
  exact w016201 hG d _

theorem w064129 (hG : w767388 G) (S N : ℕ) : w016447 S N ≤ G^[S] N := by
  induction S generalizing N with
  | zero => exact le_rfl
  | succ S ih =>
    have hN : (N + 1) * N ≤ G N := by
      have := v032406 hG N
      nlinarith
    show max N (w016447 S ((N + 1) * N)) ≤ G^[S + 1] N
    rw [Function.iterate_succ_apply]
    exact max_le ((w016201 hG (S + 1) N).trans_eq (Function.iterate_succ_apply G S N))
      ((ih _).trans (hG.1.iterate S hN))

theorem w871744 (hG : w767388 G) (s n k : ℕ) :
    w016447 ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n ≤ w126701 G (s + n + k) := by
  set b := s + n + k with hb
  set S := (s + 1) * (n - 1) with hS
  have w075897 := v032406 hG b
  have hnk : n * k ≤ G b := by
    have : n * k ≤ b * b := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hx : w016447 S (n * k) ≤ G^[S + 2] b := by
    refine (w064129 hG S _).trans ((hG.1.iterate S hnk).trans ?_)
    rw [← Function.iterate_succ_apply]
    exact w496146 hG (by omega) b
  have hy : 2 * (s + 1) * n ≤ G^[S + 2] b := by
    have h1 : 2 * (s + 1) * n ≤ 2 * G b := by
      have : (s + 1) * n ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have h2 := v032406 hG (G b)
    have h3 : G (G b) ≤ G^[S + 2] b := w496146 hG (i := 2) (by omega) b
    exact (h1.trans (by nlinarith)).trans h3
  have hsum : w016447 S (n * k) + 2 * (s + 1) * n ≤ G^[S + 3] b := by
    have h2 := v032406 hG (G^[S + 2] b)
    rw [Function.iterate_succ_apply']
    nlinarith
  have w578794 : S + 3 ≤ G^[99] b := by
    have : S ≤ (b + 1) * b := Nat.mul_le_mul (by omega) (by omega)
    refine le_trans ?_ (w496146 hG (i := 1) (by omega) b)
    show S + 3 ≤ G b
    nlinarith
  exact hsum.trans (w496146 hG w578794 b)

end w513652

open w513652 in
theorem w666411 : w513652 := by
  intro clear G G' w513829 s n k hn
  refine ⟨w439130.w966260.w451509.w016447 ((s + 1) * (n - 1)) (n * k) + 2 * (s + 1) * n,
    (w871744 w513829.1 s n k).trans (w513829.2 _), ?_⟩
  intro p _ hp K _ _ _ Q w307765 w305288
  exact w610707 clear hn (fun p _ hp' => w439130.w966260.w451509.w488105 _ _ p hp') p hp K Q w307765 w305288

end w439130.V.w618655.v477383
