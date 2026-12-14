module
public import P.M71145
public import P.M78638
public import P.M60411
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial v100749

namespace v100749.w768258

variable {ι B : Type} [CommRing B] (C : w768258 ι B)

structure w101124 (𝔞 : Ideal (MvPolynomial ι B)) : Prop where
  rank_zero : C.rank 0 = 1
  w224478 : ∀ k, C.twist 0 k = 0
  w196857 : ∀ v : Fin (C.rank 0) → MvPolynomial ι B,
    (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞

def w659866 (r t : ℕ) : Prop := ∀ j ≤ r, ∀ l, C.twist j l ≤ t

end v100749.w768258

namespace w451509

def w266255 (t r : ℕ) : ℕ := t + 1 - r

def w384878 (n₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (B ι : Type) [CommRing B] [Fintype ι] [LinearOrder ι] (C : w768258 ι B)
    (𝔞 : Ideal (MvPolynomial ι B)) (t : ℕ) (d₀ : ℤ), C.w101124 𝔞 →
    (∀ j, j + 2 ≤ Fintype.card ι → C.w219418 j d₀) → C.w659866 (Fintype.card ι) t →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (B' ν : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ t (Fintype.card ι) ≤ m →
      w712523 (w266051 𝔞 (ν →₀ B')) (w058857 𝔞 (ν →₀ B')) q m

theorem w075921 : Primrec₂ w266255 :=
  Primrec.nat_sub.comp (Primrec.succ.comp Primrec.fst) Primrec.snd

theorem w413098 : Computable₂ w266255 := w075921.to_comp

theorem w384878.mono {n₀ n₁ : ℕ → ℕ → ℕ} (h : w384878 n₀)
    (hn : ∀ t r, n₀ t r ≤ n₁ t r) : w384878 n₁ :=
  fun B ι _ _ _ C 𝔞 t d₀ hC hex w895881 hloc B' ν _ _ q m hm =>
    h B ι C 𝔞 t d₀ hC hex w895881 hloc B' ν q m ((hn _ _).trans hm)

section

variable {B ι : Type} [CommRing B] {C : w768258 ι B}

theorem w398212 (C : w768258 ι B) (r : ℕ) : ∃ t, C.w659866 r t := by
  refine ⟨(Finset.range (r + 1)).sup fun j => Finset.univ.sup fun l => (C.twist j l).toNat,
    fun j hj l => (Int.self_le_toNat _).trans (Int.ofNat_le.mpr ?_)⟩
  exact (Finset.le_sup (f := fun l => (C.twist j l).toNat) (Finset.mem_univ l)).trans
    (Finset.le_sup (f := fun j => Finset.univ.sup fun l => (C.twist j l).toNat)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

theorem w237010 {j : ℕ}
    (h : ∀ v, (C.diff j).mulVec v = 0 → ∃ u, (C.diff (j + 1)).mulVec u = v) (d₀ : ℤ) :
    C.w219418 j d₀ :=
  fun _ _ v _ w573381 => h v w573381

variable [Fintype ι] [LinearOrder ι] [Nonempty ι] {𝔞 : Ideal (MvPolynomial ι B)} {t : ℕ} {d₀ : ℤ}

theorem w810876 (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.w219418 j d₀)
    (w895881 : C.w659866 (Fintype.card ι) t) {m : ℤ} (hm : t < m + Fintype.card ι) (n : ℕ) :
    C.w063404 0 n m := by
  rcases le_or_gt n (Fintype.card ι) with hn | hn
  · exact w856819 ι B C n m d₀ hn (fun j hj => hex j (by omega))
      fun l => (w895881 _ (Nat.sub_le _ _) l).trans_lt hm
  · exact w220098 C n m hn

theorem w783749 (hC : C.w101124 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.w219418 j d₀)
    (w895881 : C.w659866 (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) {m : ℤ}
    (hm : t < m + Fintype.card ι) : Module.Flat B (C.w582376 m) :=
  w498011 w022351 ι B C m
    (fun n _ => w810876 hex w895881 hm n)
    fun J w513829 => w486228 ι B C 𝔞 hC.w224478 hC.w196857 hloc J w513829 m

theorem w849746 (hC : C.w101124 𝔞)
    (hex : ∀ j, j + 2 ≤ Fintype.card ι → C.w219418 j d₀)
    (w895881 : C.w659866 (Fintype.card ι) t)
    (hloc : ∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c))))
    {R : Type} [CommRing R] (φ : B →+* R) (q : ℕ) {m : ℕ}
    (hm : w266255 t (Fintype.card ι) ≤ m) : v160468.w365327 (𝔞.map (map φ)) q m := by
  let _ := φ.toAlgebra
  have hex' : ∀ j, j + 2 ≤ Fintype.card ι →
      (C.v288993 φ).w219418 j (max d₀ (t + 1 - Fintype.card ι)) := fun j hj =>
    w994067 ι B R C _ (Fintype.card ι - 1)
      (fun i hi d hd => hex i (by omega) d ((le_max_left _ _).trans hd))
      (fun d hd => w783749 hC hex w895881 hloc
        (by have := (le_max_right _ _).trans hd; omega)) j (by omega)
  exact w023331 ι R (C.v288993 φ) (𝔞.map (map φ)) hC.rank_zero
    hC.w224478 (w772016 ι B R φ C 𝔞 hC.w196857) q m
    (w810876 hex' w895881 (by unfold w266255 at hm; omega) q)

end

theorem w742144 : w384878 w266255 := by
  intro B ι _ _ _ C 𝔞 t d₀ hC hex w895881 hloc B' ν _ _ q m hm
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine w380076 ι B B' ν 𝔞 q m ?_
    rw [Fintype.card_eq_zero, w266255] at hm
    omega
  exact w485726 ι B B' ν 𝔞 q m
    (w849746 hC hex w895881 hloc (algebraMap B B') q hm)

theorem w752233 : w384878 fun t _ => t + 1 :=
  w742144.mono fun _ _ => Nat.sub_le _ _

theorem w107030 (B : Type) [CommRing B] :
    (w078497 B).w101124 (Ideal.span {X 0}) ∧
      (w078497 B).w659866 1 1 := by
  refine ⟨⟨rfl, fun _ => rfl, ?_⟩, fun j hj _ => Int.ofNat_le.mpr hj⟩
  change ∀ v : Fin 1 → MvPolynomial (Fin 1) B,
    (∃ u : Fin 1 → _, (Matrix.of fun _ _ : Fin 1 => X 0).mulVec u = v) ↔ ∀ k, v k ∈ _
  intro v
  simp only [funext_iff, Fin.forall_fin_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, Ideal.mem_span_singleton]
  exact ⟨fun ⟨u, hu⟩ => ⟨u 0, hu.symm⟩, fun ⟨a, ha⟩ => ⟨fun _ => a, ha.symm⟩⟩

end w451509

end w439130.w611278
