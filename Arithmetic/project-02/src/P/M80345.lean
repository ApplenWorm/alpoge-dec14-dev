import P.M06405
noncomputable section
namespace w439130.w618655.w390977
open MvPolynomial V.w052580 w824234 Encodable
open scoped Classical

abbrev w056205 : Type := (List v107705 × ℕ × ℕ × ℕ) × v107705

theorem w077055 (T : v483322) (C : w618655.v794786) :
    v750849 fun (a : List v107705 × ℕ × ℕ × ℕ) (_ : ℕ → ℂ) => w618655.w731757 a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  have hc : v425721 fun (q : w056205 × ℕ) w => v189870 (w 1) (fun i => w (2 * i)) q.2 :=
    T.term.cons (φ := fun (_ : w056205) w => w 1) (ψ := fun (q : w056205 × ℕ) w => w (2 * q.2))
      (T.term.var (Computable.const 1)) (T.term.var (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to_comp)
  have w107972 : v425721 fun (b : w056205) w => b.2.val (v189870 (w 1) fun i => w (2 * i)) :=
    T.term.val (c := fun b : w056205 => b.2) Computable.snd hc
  have S1 : v310521 fun (b : w056205) w => b.2.val (v189870 (w 1) fun i => w (2 * i)) ≠ 0 :=
    w241110 T w107972 (v087576 T)
  have w573381 : Primrec fun s : w056205 × ℕ => if s.2 = 0 then 1 else 2 * (s.2 - 1) :=
    Primrec.ite (w443488.comp Primrec.snd) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
  have hNF : v750849 fun (b : w056205) w => ∃ x, w618655.Proj b.1.1 b.1.2.1 x ∧ w618655.w383403 b.1.2.1 x ∧
      w618655.v169189 b.1.2.1 x b.1.2.2.1 b.1.2.2.2 (fun i => v189870 (w 1) (fun i => w (2 * i)) (i + 1))
        (v189870 (w 1) (fun i => w (2 * i)) 0) :=
    w870796 T (w160401 T) (f := fun b : w056205 => b.1) Computable.fst w573381.to_comp fun b w => by simp
  have w649985 := C w056205 _ hNF
  have w926895 : v750849 fun (b : w056205) γ => ∃ τ, b.2.val (v189870 τ γ) ≠ 0 :=
    w926459 (w871941 T S1.1) fun b γ => by
      simp only [w231015, w610320]
      exact w393185
  have E2 : v750849 fun (b : w056205) γ => ¬∃ τ, b.2.val (v189870 τ γ) ≠ 0 ∧ ¬∃ x, w618655.Proj b.1.1 b.1.2.1 x ∧
      w618655.w383403 b.1.2.1 x ∧ w618655.v169189 b.1.2.1 x b.1.2.2.1 b.1.2.2.2 γ τ :=
    C w056205 _ (w926459 (w871941 T (T.w773799.and S1.1 w649985)) fun b γ => by
      simp only [w231015, w610320]
      exact w393185)
  have w909033 := T.w773799.any (l := fun a : List v107705 × ℕ × ℕ × ℕ => w634149 a.2.2.2) (T.w773799.and w926895 E2)
    (w195647.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  have hodd := w870796 T w909033 (f := fun a : List v107705 × ℕ × ℕ × ℕ => a)
    (v := fun s : (List v107705 × ℕ × ℕ × ℕ) × ℕ => 2 * s.2 + 1) Computable.id
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to_comp
    (S := fun a w => ∃ p ∈ w634149 a.2.2.2, (∃ τ, p.val (v189870 τ fun i => w (2 * i + 1)) ≠ 0) ∧
      ¬∃ τ, p.val (v189870 τ fun i => w (2 * i + 1)) ≠ 0 ∧ ¬∃ x, w618655.Proj a.1 a.2.1 x ∧ w618655.w383403 a.2.1 x ∧
        w618655.v169189 a.2.1 x a.2.2.1 a.2.2.2 (fun i => w (2 * i + 1)) τ) fun _ _ => Iff.rfl
  refine w926459 (w871941 T hodd) fun a _ => ?_
  simp only [w329752]
  constructor
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, w132881.2 hp, h1, ?_⟩
    rintro ⟨τ, hτ, hn⟩
    exact hn (h2 τ hτ)
  · rintro ⟨γ, p, hp, h1, h2⟩
    refine ⟨γ, p, w132881.1 hp, h1, fun τ hτ => ?_⟩
    by_contra hn
    exact h2 ⟨τ, hτ, hn⟩

end w439130.w618655.w390977
