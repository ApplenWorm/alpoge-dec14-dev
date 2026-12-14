import P.M16746
import P.M66159
import P.M99259

set_option autoImplicit false
noncomputable section
namespace w258468.w069090.Y
open MvPolynomial Filter
open w848704 (w687479)
open w756626 (w179820 U w020736 v071449)
open w955610 (w001567)
open Fintype (card)

variable {ι K : Type} [Fintype ι] [Field K] [Algebra w687479 K]
abbrev w299855 (ι : Type) := MvPolynomial ι w687479

def w990750 (G : ℕ → ℕ) (c k : ℕ) : ℕ := (U 30 ∘ G)^[k] c

theorem w308755 (G : ℕ → ℕ) (c k : ℕ) : w990750 G c (k + 1) = U 30 (G (w990750 G c k)) := Function.iterate_succ_apply' _ _ _

def w929671 (g : ℕ) (t : ι → K) : Set (w299855 ι) := {P | v071449 g P ∧ aeval t P = 0}

theorem w069638 {g : ℕ} {t : ι → K} {P : w299855 ι} : P ∈ w929671 g t ↔ v071449 g P ∧ aeval t P = 0 := Iff.rfl

theorem w909550 {t : ι → K} {P : w299855 ι} : P ∈ w001567 w687479 t ↔ aeval t P = 0 := RingHom.mem_ker

theorem w065442 (t : ι → K) : (w001567 w687479 t).IsPrime := RingHom.ker_isPrime _

theorem w581208 (p : Ideal (w299855 ι)) [p.IsPrime] : p.height ≤ (card ι : ℕ∞) := by
  have h := Ideal.height_le_ringKrullDim_of_isPrime (I := p)
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field, zero_add,
    Nat.card_eq_fintype_card] at h
  first
  | exact_mod_cast h
  | exact WithBot.coe_le_coe.mp h

theorem w736350 (w712678 : w756626.w314714) {G : ℕ → ℕ} (hG : ∀ n, n ≤ G n) {t : ι → K} {m : ℕ} (hm : card ι ≤ m) {I : Ideal (w299855 ι)}
    (hI : w020736 (G m) I) (ht : I ≤ w001567 w687479 t) :
    ∃ q : Ideal (w299855 ι), q.IsPrime ∧ I ≤ q ∧ w020736 (U 30 (G m)) q ∧ q ≤ w001567 w687479 t := by
  haveI := w065442 t
  obtain ⟨q, hq, hqt⟩ := Ideal.exists_minimalPrimes_le ht
  have hc : card ι + card Empty ≤ G m := by rw [Fintype.card_empty, add_zero]; exact hm.trans (hG m)
  exact ⟨q, hq.1.1, hq.1.2, ((w712678 K ι Empty (G m) hc).2.1 I hI q hq).mono (w756626.w185369 (by omega) le_rfl), hqt⟩

theorem w853816 (w712678 : w756626.w314714) : w258468.Y.w273120 := by
  intro K ι _ _ _ _ _ G w723505 hG t
  have : Countable w687479 := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ w687479).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
  have w291209 : ∀ k, card ι ≤ w990750 G (card ι) k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [w308755]; exact ih.trans ((hG _).trans (w756626.w187501 _ _))
  have w920414 : ∀ k : ℕ, (∃ n ≤ w990750 G (card ι) k, ∃ ξ : ι → K, w179820 n ξ ∧ w756626.w997872 (G n) (w001567 w687479 ξ) t) ∨
      ∃ p : Ideal (w299855 ι), p.IsPrime ∧ w020736 (w990750 G (card ι) (k + 1)) p ∧ p ≤ w001567 w687479 t ∧ ((k : ℕ) : ℕ∞) ≤ p.height := by
    intro k
    induction k with
    | zero =>
      right
      obtain ⟨q, hq, -, w403134, hqt⟩ := w736350 w712678 hG (w291209 0) (I := Ideal.span (w929671 (G (w990750 G (card ι) 0)) t))
        (w756626.w020736.v376620 rfl fun P hP => (w069638.1 hP).1) (Ideal.span_le.2 fun P hP => w909550.2 (w069638.1 hP).2)
      refine ⟨q, hq, ?_, hqt, by simp⟩
      rw [w308755]; exact w403134
    | succ k ih =>
      rcases ih with ⟨n, hn, h⟩ | ⟨p, hp, hpI, w167635, hk⟩
      · refine Or.inl ⟨n, hn.trans ?_, h⟩
        rw [w308755]; exact (hG _).trans (w756626.w187501 _ _)
      · haveI := hp
        by_cases hg : w756626.w997872 (G (w990750 G (card ι) (k + 1))) p t
        · obtain ⟨η, hη⟩ : ∃ η : ι → K, w001567 w687479 η = p := gen w687479 K p
          refine Or.inl ⟨w990750 G (card ι) (k + 1), le_rfl, η, And.intro (w291209 _) (by rw [hη]; exact hpI), ?_⟩
          show w756626.w997872 _ (w001567 w687479 η) t
          rw [hη]; exact hg
        · obtain ⟨P, hP, w462405, hPp⟩ : ∃ P : w299855 ι, v071449 (G (w990750 G (card ι) (k + 1))) P ∧ aeval t P = 0 ∧ P ∉ p := by
            by_contra hc
            push_neg at hc
            exact hg (And.intro w167635 fun P hP h0 => hc P hP h0)
          have hp' : p = Ideal.span {P ∈ p | v071449 (w990750 G (card ι) (k + 1)) P} := hpI
          have hI : w020736 (G (w990750 G (card ι) (k + 1))) (p ⊔ Ideal.span (w929671 (G (w990750 G (card ι) (k + 1))) t)) :=
            w756626.w020736.v376620 ((congrArg (· ⊔ Ideal.span (w929671 (G (w990750 G (card ι) (k + 1))) t)) hp').trans
              (Ideal.span_union _ _).symm) (by
                rintro Q (hQ | hQ)
                · exact hQ.2.mono (hG _)
                · exact (w069638.1 hQ).1)
          obtain ⟨q, hq, hIq, w403134, hqt⟩ := w736350 w712678 hG (w291209 (k + 1)) hI
            (sup_le w167635 (Ideal.span_le.2 fun Q hQ => w909550.2 (w069638.1 hQ).2))
          haveI := hq
          have hlt : p < q := lt_of_le_of_ne (le_sup_left.trans hIq) fun e =>
            hPp (by rw [e]; exact hIq (Ideal.mem_sup_right (Ideal.subset_span (w069638.2 ⟨hP, w462405⟩))))
          have hh := Ideal.height_add_one_le_of_lt_of_isPrime hlt
          refine Or.inr ⟨q, hq, ?_, hqt, ?_⟩
          · rw [w308755]; exact w403134
          · push_cast
            exact (add_le_add hk (le_refl 1)).trans hh
  rcases w920414 (card ι + 1) with ⟨n, hn, h⟩ | ⟨p, hp, -, -, hk⟩
  · exact ⟨n, hn, h⟩
  · haveI := hp
    exact absurd (hk.trans (w581208 p)) (by norm_cast <;> omega)

end w258468.w069090.Y
