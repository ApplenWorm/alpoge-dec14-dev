module

public import P.M04412
public import P.M67862
public import P.M08473

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961.w560388.w846893 MvPolynomial w439130.V.v621234.w731818 w439130.V.v621234.Affine
open w439130.w966260.v542217 (w007973)

section elimination
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
private theorem w744804 (h0 : ∀ l, 1 ≤ dep l) (l : ι) :
    w199037 p dep K (X l) = X (w846084.v906890 h0 l) ^ p ^ (dep l - 1) := by
  rw [w199037, aeval_X, ← w846084.w995281 (p := p) (w846084.v906890 h0 l)]
  rfl

private theorem w595817 [Finite ι] (h1 : ∀ l, dep l = 1) {Q : v129527 K dep} {γ : ℝ}
    (hQ : Q ≠ 0) (hγ : Q ∈ w548977 p dep K 1 γ) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ (δ : ℝ) = γ ∧
      w199037 p dep K h = Q := by
  have := Fintype.ofFinite ι
  have h0 : ∀ l, 1 ≤ dep l := fun l => (h1 l).ge
  obtain ⟨h, hh, hs⟩ := w846084.w767608 (w744804 (p := p) h0) (R := Q) fun b _ =>
    w846084.w538312 (fun l l' hl => congrArg (fun w : v973332 dep => w.1.1) hl)
      (fun w hw => absurd ⟨w.1.1, Subtype.ext (Prod.ext rfl
        (Nat.lt_one_iff.1 (h1 _ ▸ w.2)).symm)⟩ hw)
      fun l => by rw [h1, Nat.sub_self, pow_zero]; exact one_dvd _
  have w713276 : h ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hh, map_zero])
  have w795580 : ∀ a ∈ h.support, (Finsupp.weight (1 : ι → ℕ) a : ℝ) = γ := fun a ha => by
    rw [← w846084.w465123 (p := p) h0]
    exact w423200.1 hγ _ (hs a ha)
  obtain ⟨a, ha⟩ := support_nonempty.2 w713276
  refine ⟨h, Finsupp.weight (1 : ι → ℕ) a, w713276, fun b hb => ?_, w795580 a ha, hh⟩
  exact_mod_cast (w795580 b (mem_support_iff.2 hb)).trans (w795580 a ha).symm

private theorem w907220 [Finite ι] [DecidableEq ι] [CharP K p] [Infinite K] {l : ι}
    (hl : 2 ≤ dep l) {Q : v129527 K dep} {γ : ℝ} {N : ℕ} (hQ : Q ≠ 0) (hγ : Q ∈ w548977 p dep K 1 γ)
    (hN : γ ≤ N) (hp : N < p) :
    ∃ (Q' : v129527 K (Function.update dep l (dep l - 1))) (γ' : ℝ), Q' ≠ 0 ∧ Q' ∈ w548977 p _ K 1 γ' ∧
      γ' ≤ ((N + 1) * N : ℕ) ∧ w401531 p dep _ K Q' ∈ w652669 p 2 Q := by
  have := Fintype.ofFinite ι
  let y : v973332 dep := ⟨(l, dep l - 1), by dsimp only; omega⟩
  have hy : y.1.2 + 1 = dep y.1.1 := by dsimp only [y]; omega
  have hy0 : y.1.2 ≠ 0 := by dsimp only [y]; omega
  obtain ⟨Q₁, γ₁, hQ₁, w437305, hle₁, w731726, hs₁⟩ :=
    w542307 hy hy0 hQ hγ (hN.trans_lt (Nat.cast_lt.2 hp))
  obtain ⟨Q', γ', hQ', hγ', hle', hD'⟩ := w631856 hy hy0 hQ₁ w437305 hs₁
  refine ⟨Q', γ', hQ', hγ', ?_, ?_⟩
  · have h0 := w846084.w555270 hQ hγ
    push_cast
    nlinarith
  · rw [← one_add_one_eq_two]
    exact w067411 w731726 hD'

end elimination

private theorem w463465 (S N : ℕ) (p : ℕ) [Fact p.Prime] (hp : (N + 1) ^ 2 ^ S < p)
    (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] (dep : ι → ℕ)
    (Q : v129527 K dep) (γ : ℝ) (h0 : ∀ l, 1 ≤ dep l) (hS : ∑ l, (dep l - 1) ≤ S) (hQ : Q ≠ 0)
    (hγ : Q ∈ w548977 p dep K 1 γ) (hN : γ ≤ N) :
    ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ (N + 1) ^ 2 ^ S ∧
      w199037 p dep K h ∈ w652669 p (2 * S) Q := by
  classical
  induction S generalizing N dep Q γ with
  | zero =>
    have h1 : ∀ l, dep l = 1 := fun l => by
      have := (Finset.single_le_sum (f := fun l => dep l - 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ l)).trans hS
      have := h0 l
      omega
    obtain ⟨h, δ, hh, hδ, w646079, rfl⟩ := w595817 h1 hQ hγ
    refine ⟨h, δ, hh, hδ, ?_, w846084.w772659 (by positivity) _⟩
    have : δ ≤ N := Nat.cast_le.1 (w646079.trans_le hN)
    simp only [pow_zero, pow_one]
    omega
  | succ S ih =>
    have w729679 : N + 1 ≤ (N + 1) ^ 2 ^ (S + 1) := Nat.le_self_pow (by positivity) _
    by_cases h1 : ∀ l, dep l = 1
    · obtain ⟨h, δ, hh, hδ, w646079, rfl⟩ := w595817 h1 hQ hγ
      have : δ ≤ N := Nat.cast_le.1 (w646079.trans_le hN)
      exact ⟨h, δ, hh, hδ, by omega, w846084.w772659 (by positivity) _⟩
    obtain ⟨l, hl⟩ := not_forall.1 h1
    have w667311 : 2 ≤ dep l := by have := h0 l; omega
    obtain ⟨Q', γ', hQ', hγ', hN', hD⟩ := w907220 w667311 hQ hγ hN (by omega)
    obtain ⟨hle, w918091, hS'⟩ := w846084.w456006 h0 w667311 hS
    have w424931 : ((N + 1) * N + 1) ^ 2 ^ S ≤ (N + 1) ^ 2 ^ (S + 1) := by
      rw [pow_succ', pow_mul]
      exact Nat.pow_le_pow_left (by rw [sq]; nlinarith [Nat.zero_le N]) _
    obtain ⟨h, δ, hh, hδ, w407098, hb⟩ :=
      ih ((N + 1) * N) (w424931.trans_lt hp) _ Q' γ' w918091 hS' hQ' hγ' hN'
    refine ⟨h, δ, hh, hδ, w407098.trans w424931, ?_⟩
    have h2 : (2 * (S + 1 : ℕ) : ℝ) = 2 + 2 * S := by push_cast; ring
    rw [← w856641 hle w918091 h, h2]
    exact w067411 hD (w930522 hle hb)

private theorem w288987 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : G^[3] b ≤ w126701 G b := by
  have w759487 : id ≤ G := fun x => by
    have h1 : x + 2 ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 x
    change x ≤ G x
    omega
  have hmono := Function.monotone_iterate_of_id_le w759487
  refine hmono ?_ b
  have h1 : G^[1] b ≤ G^[99] b := hmono (by norm_num) b
  have h2 : 2 ^ 2 ≤ (b + 2) ^ (b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 := hG.2 b
  simp only [Function.iterate_one] at h1
  omega

private theorem w810593 {G : ℕ → ℕ} (hG : w767388 G) (s n k : ℕ) :
    (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) + 2 * (s + 1) * n ≤ G^[3] (s + n + k) := by
  set b := s + n + k
  set y := G b
  set z := G y
  have hy : (b + 2) ^ (b + 2) ≤ y := hG.2 b
  have hz : (y + 2) ^ (y + 2) ≤ z := hG.2 y
  have hw : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have hb2 : (b + 2) ^ 2 ≤ y := (Nat.pow_le_pow_right (by omega) (by omega)).trans hy
  have hyz : 2 ^ y ≤ z := (Nat.pow_le_pow_left (by omega) _).trans
    ((Nat.pow_le_pow_right (by omega) (by omega)).trans hz)
  have hy2 : (y + 2) ^ 2 ≤ z := (Nat.pow_le_pow_right (by omega) (by omega)).trans hz
  have hsq : ∀ u v, u ≤ b + 2 → v ≤ b + 2 → u * v ≤ y := fun u v hu w573381 =>
    (Nat.mul_le_mul hu w573381).trans ((sq (b + 2)).symm.le.trans hb2)
  have hS : (s + 1) * (n - 1) ≤ y := hsq _ _ (by omega) (by omega)
  have hN : n * k ≤ y := hsq _ _ (by omega) (by omega)
  have hsn : (s + 1) * n ≤ y := hsq _ _ (by omega) (by omega)
  have w462571 : (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1)) ≤ (z + 1) ^ z :=
    (Nat.pow_le_pow_left (by nlinarith) _).trans (Nat.pow_le_pow_right (by omega)
      ((Nat.pow_le_pow_right (by omega) hS).trans hyz))
  have w885757 : 2 * (s + 1) * n ≤ z := by
    have h1 : 2 * (s + 1) * n = 2 * ((s + 1) * n) := by ring
    have h2 : 2 * y ≤ (y + 2) ^ 2 := by nlinarith
    omega
  have hlast : (z + 1) ^ z + z ≤ (z + 2) ^ (z + 2) := by
    have h1 : (z + 1) ^ z ≤ (z + 2) ^ z := Nat.pow_le_pow_left (by omega) _
    have h2 : 1 ≤ (z + 2) ^ z := Nat.one_le_pow _ _ (by omega)
    calc (z + 1) ^ z + z ≤ (z + 2) ^ z + (z + 2) ^ z * z :=
          add_le_add h1 (Nat.le_mul_of_pos_left z h2)
      _ = (z + 2) ^ z * (z + 1) := by ring
      _ ≤ (z + 2) ^ z * (z + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
      _ = (z + 2) ^ (z + 2) := by ring
  exact (show _ ≤ (z + 2) ^ (z + 2) by omega).trans hw

theorem w666411 : w513652 := by
  intro clear G G' hG s n k hn
  have w926297 : w767388 G := hG.1
  set κ := (n * k + 1) ^ 2 ^ ((s + 1) * (n - 1))
  refine ⟨κ + 2 * (s + 1) * n, (w810593 w926297 s n k).trans
    ((w288987 w926297 _).trans (hG.2 _)), fun p _ hp K _ _ _ Q w307765 w305288 => ?_⟩
  classical
  obtain ⟨Qs, w442760, w005232⟩ := clear p K (Fin s) n k Q hn w305288
  have w901466 : ev K _ (w893768 p K s n) Qs = Q := by
    have h1 := w005232 (w007973 K n (Fin s)) 1 (w317477 p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, w323136] at h1
    exact h1
  have w601673 : Qs ≠ 0 := fun h => w307765 (by rw [← w901466, h, map_zero])
  obtain ⟨h, δ, w767044, hhom, w407098, w468990⟩ := w463465 ((s + 1) * (n - 1)) (n * k) p
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) K (Option (Fin s)) (fun _ => n) Qs ((n * k : ℕ) : ℝ)
    (fun _ => hn) (by simp) w601673 w442760 le_rfl
  have w477261 := w202732 w442760 (w952297 (fun _ => hn) hhom) w468990
  obtain ⟨T, hT⟩ : ∃ T : Set (w007973 K n (Fin s)), T = {x | ∃ J : v174850 fun _ : Fin s => n,
      v957260 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ w271546 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ), x = A * D p K J Q} :=
    ⟨_, rfl⟩
  have hc0 : 2 * ((s + 1) * (n - 1)) ≤ 2 * (s + 1) * n := by
    have := Nat.sub_le n 1
    nlinarith
  have key : ∀ I : v174850 fun _ : Option (Fin s) => n, v957260 p 1 I ≤ 2 * (((s + 1) * (n - 1) : ℕ) : ℝ) →
      ∀ A ∈ w271546 p (fun _ : Option (Fin s) => n) K 1 (δ : ℝ),
      ev K _ (w893768 p K s n) (D p K I Qs * A) ∈ Submodule.span K T := by
    intro I hI A hA
    have hI' : v957260 p 1 I ≤ ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) := by exact_mod_cast hI
    have hw := w463160 (p := p) hn hI'
    obtain ⟨t, c, w354342, hc⟩ := w420143 (k := k)
      (N := 2 * ((s + 1) * (n - 1)) * p ^ (n - 1) + 1) (Nat.succ_pos _) w005232 I
      (by push_cast at hw ⊢; linarith)
    rw [map_mul, w354342, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases w277847 : c J = 0
    · rw [w277847, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hc J w277847
    have hA' : A ∈ w271546 p _ K 1 (κ : ℝ) :=
      w606670.2 fun a ha => (w606670.1 hA a ha).trans (by exact_mod_cast w407098)
    have h1 : c J ∈ w271546 p _ K 1 ((2 * ((s + 1) * (n - 1)) : ℕ) : ℝ) :=
      w420796 hn hcF (hJI.trans hw)
    have h2 := w294710 h1 (w678514 hn hA')
    refine Submodule.subset_span ?_
    rw [hT]
    refine ⟨J, (w601685 hn (hJI.trans hw)).trans (by exact_mod_cast hc0),
      c J * ev K _ (w893768 p K s n) A,
      w606670.2 fun a ha => (w606670.1 h2 a ha).trans ?_, by ring⟩
    have : 2 * ((s + 1) * (n - 1)) + κ ≤ κ + 2 * (s + 1) * n := by omega
    exact_mod_cast this
  have hσ : ev K _ (w893768 p K s n) (w199037 p (fun _ : Option (Fin s) => n) K h) ∈
      Submodule.span K T := by
    refine (Submodule.span_le
      (p := (Submodule.span K T).comap (ev K _ (w893768 p K s n)).toLinearMap)).2 ?_ w477261
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [w182512 hn] at hσ
  subst hT
  obtain ⟨m, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : v174850 fun _ : Fin s => n, v957260 p 1 J ≤ ((2 * (s + 1) * n : ℕ) : ℝ) ∧
      ∃ A ∈ w271546 p (fun _ : Fin s => n) K 1 ((κ + 2 * (s + 1) * n : ℕ) : ℝ),
        (g i : w007973 K n (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J w513829 A hA hgA using hg
  refine ⟨m, J, fun i => f i • A i, w754557 K s h, w047917 hhom w767044,
    (w834474 hhom).trans (w407098.trans (Nat.le_add_right _ _)), ?_,
    fun i => ⟨w513829 i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end w439130.V.w618655.v477383
