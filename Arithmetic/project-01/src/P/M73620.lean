import P.M30883
import P.M76122

set_option autoImplicit false
noncomputable section
namespace w872523.P.w634964
open Matrix w595962 CategoryTheory AlgebraicGeometry

theorem v761929 {K : w807688.w870640} {A : w807688.w589644 K} {e : w807688.w340002 →+* ℂ} (F : w683817 A e (w807688.dim A))
    {U : A.X.left.Opens} {t : Fin (w807688.dim A) → Γ(A.X.left, U)}
    {u : (Fin (w807688.dim A) → ℂ) →+ w807688.w300491 A (e.comp (algebraMap K _))} (x : w807688.w236420 t u) :
    ∃ P, v359387 u.ker P F.complex ∧ ∀ z, u (P *ᵥ z) = F.exp (F.period *ᵥ z) := by
  have a : v790910.w236420 (X := w357067.w664428.w321856 A) t u := ⟨x.1, x.2, x.3, x.4⟩
  have b : v790910.w236420 (X := w357067.w664428.w321856 A) F.parameter F.exp := ⟨F.w930496.1, F.w930496.2, F.w930496.3, F.w930496.4⟩
  obtain ⟨T, h⟩ := w420026 (A := w357067.w664428.w321856 A) (e := e) a b
  obtain ⟨T', h'⟩ := w420026 (A := w357067.w664428.w321856 A) (e := e) b a
  exact ⟨_, v072991 u F.exp h h' ⟨F.w154870.2, F.kernel, F.w154870.1⟩, fun z =>
    (congrArg u (mulVec_mulVec _ _ _).symm).trans (h' _).symm⟩

theorem v008408 {K : w807688.w870640} {A : w807688.w589644 K} {e : w807688.w340002 →+* ℂ} {g : ℕ} (F : w683817 A e g)
    (s : w807688.v419327 K) (τ : ℂ →+* ℂ) (h : ∀ x, e (s.1 x) = τ (e x)) (n : ℕ+) (m q : v589840 g → ℤ)
    (k : (F.exp (F.period *ᵥ fun i => q i / (n : ℕ))).v207258 =
      w807688.w756521 τ ≫ (F.exp (F.period *ᵥ fun i => m i / (n : ℕ))).v207258) :
    (F.law s).map (· n) *ᵥ (fun i => (m i : ZMod n)) = fun i => (q i : ZMod n) := by
  have c : ∀ m : v589840 g → ℤ, F.exp (F.period *ᵥ fun i => m i / (n : ℕ)) =
      w807688.w300491.map A e rfl (F.torsion fun i => m i / n) := fun m => by
    rw [F.map_torsion]
    congr 2
    funext i
    simp
  have inj : Function.Injective (w807688.w300491.map A (i := algebraMap K w807688.w340002) e rfl) :=
    v790910.w350878 (w357067.w664428.w321856 A) e rfl
  refine (F.w151986 s n m q).1 (inj (w807688.w300491.ext ?_))
  rw [c, c] at k
  refine Eq.trans ?_ k.symm
  generalize F.torsion _ = P
  have o : e.comp (s.1 : w807688.w340002 →+* w807688.w340002) = τ.comp e := RingHom.ext h
  show w807688.w756521 e ≫ w807688.w756521 (s.1 : w807688.w340002 →+* w807688.w340002) ≫ P.v207258 =
    w807688.w756521 τ ≫ w807688.w756521 e ≫ P.v207258
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, o]

end w872523.P.w634964

open w872523.P.w634964 Matrix in
theorem w872523.P.w581605 (res : w872523.w411425) : w872523.w345119 := by
  rintro K _ A _ e g Φ χ E u ⟨F, hj, hl, -⟩ cyc inv ⟨U, t, h1, h2, h3, h4⟩
  have d := F.dim_eq
  subst d
  obtain ⟨P, b, p⟩ := v761929 F (U := U) (t := t) (u := u) ⟨h1, h2, h3, h4⟩
  refine ⟨P, by rw [hj]; exact b, fun τ fix n n0 m q k => ?_⟩
  obtain ⟨r, hr⟩ := res K e (K.map e.toRatAlgHom) fun x => ⟨x, x.2, rfl⟩
  have mem : τ ∈ w872523.w409063 (K.map e.toRatAlgHom) := (mem_fixingSubgroup_iff _).2 (by
    rintro _ ⟨x, hx, rfl⟩
    exact fix ⟨x, hx⟩)
  lift n to ℕ+ using Nat.pos_of_ne_zero n0
  refine v485831 e (r ⟨τ, mem⟩) τ (hr ⟨τ, mem⟩) n _ (cyc _ n) (v908891 (inv.2.2 (r ⟨τ, mem⟩)) n fun l => ?_)
  have := v008408 F (w872523.w670872 (r ⟨τ, mem⟩)) τ (hr ⟨τ, mem⟩) n (m l) (q l) (by
    rw [← p, ← p]
    exact k l)
  rw [← hl] at this
  exact this
