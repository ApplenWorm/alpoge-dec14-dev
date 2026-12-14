module
public import P.M29936
public import P.M79174
public import P.M56990
public import P.M57610

@[expose] public section
namespace w387988

open UpperHalfPlane

private lemma w504474 (p : ℕ) [NeZero p] (n : ℕ) :
    w996617 p ^ n = ZMod.stdAddChar (n : ZMod p) := by
  rw [w996617, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

private lemma w909802 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (w159769 : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => w159769 ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm

private lemma w307647 {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : ![a 0, u * a 1] ≠ 0 := by
  intro h
  apply ha
  have h0 : a 0 = 0 := by simpa using congrFun h 0
  have h1 : a 1 = 0 := by simpa [hu] using congrFun h 1
  funext i
  fin_cases i <;> simp [h0, h1]

theorem w042470 (hW : w341627) (hE : w032589)
    (hG : w673922) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (w159769 : l ≠ p) :
    w047692 p (w470203 (w012249 p) l) fun τ =>
      ∏ b : Fin l, (MvPolynomial.X none -
        ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (w685021 k p
            (((w893473 l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a) (w932128 l (some b) τ))) -
        (MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (w685021 k p ((l : ZMod p) • a) τ)) := by
  classical
  have hu : (l : ZMod p) ≠ 0 := w909802 hl w159769
  obtain ⟨e, he⟩ := w348430 hW k p l hl w159769
  obtain ⟨σ, hσ⟩ := w219988 p l
    ((Nat.coprime_primes hl Fact.out).mpr w159769)
  have hσ' : σ (w996617 p) = w996617 p ^ (l : ZMod p).val := by
    rw [hσ, w504474, w504474, ZMod.natCast_zmod_val]
  have hex : ∀ a : Fin 2 → ZMod p, ∃ β : ℕ → ℂ, a ≠ 0 → (∀ n, β n ∈ w012249 p) ∧
      w899367 p p (w685021 k p ![a 0, (l : ZMod p) * a 1]) β := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun h => (h ha).elim⟩
    · obtain ⟨β, hβ, w326949⟩ := hE k p _ (w307647 hu ha)
      exact ⟨β, fun _ => ⟨hβ, w326949⟩⟩
  choose c hc using hex
  have w239942 : 1 ≤ l := hl.one_lt.le
  have hA : p + (l - 1) * p = l * p := by
    have hl' : l = l - 1 + 1 := by omega
    conv_rhs => rw [hl']
    ring
  let c' : (Fin 2 → ZMod p) → ℕ → ℂ := fun a n =>
    if (l - 1) * p ≤ n then c a (n - (l - 1) * p) else 0
  have hc' : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      ∀ n, c' a n ∈ w012249 p := by
    intro a ha n
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    simp only [c']
    split_ifs
    · exact (hc a ha').1 _
    · exact (w012249 p).zero_mem
  have hF : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      w899367 p (l * p) (w685021 k p ![a 0, (l : ZMod p) * a 1]) (c' a) := by
    intro a ha
    have h := ((hc a (Finset.mem_filter.mp ha).2).2).w139469 ((l - 1) * p)
    rwa [hA] at h
  have hH : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      w899367 p (l * p) (w685021 k p ((l : ZMod p) • a))
      fun n => σ (c' a n) := by
    intro a ha
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    obtain ⟨β, -, w326949⟩ := hE k p ((l : ZMod p) • a) (smul_ne_zero hu ha')
    have w619250 : ![(l : ZMod p) * ![a 0, (l : ZMod p) * a 1] 0, ![a 0, (l : ZMod p) * a 1] 1] =
        (l : ZMod p) • a := by
      funext i
      fin_cases i <;> simp
    have w779677 := hG k p ![a 0, (l : ZMod p) * a 1] (l : ZMod p) σ (c a) β
      (w307647 hu ha') hu hσ' (hc a ha').2 (by rw [w619250]; exact w326949)
    have h0 : w899367 p p (w685021 k p ((l : ZMod p) • a)) fun n => σ (c a n) := by
      simp only [w779677]
      exact w326949
    have h := h0.w139469 ((l - 1) * p)
    rw [hA] at h
    convert h using 2 with n
    simp only [c']
    split_ifs <;> simp
  have key := w349434 p l hl hσ _ hc' hF hH
  convert key using 3 with τ
  refine Fintype.prod_equiv e _ _ fun b => ?_
  refine congrArg (HSub.hSub _) (Finset.sum_congr rfl fun a _ => ?_)
  simp only [w685021, he]

end w387988
