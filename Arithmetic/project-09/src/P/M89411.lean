import P.M60637

namespace w439130.w824234

namespace w506876

open MvPolynomial V.w052580

theorem w907021 {σ : Type} (y : ℕ → MvPolynomial σ ℤ) (p : v107705) :
    p.val y = aeval y (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [v107705.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem w943611 {β : Type} {l : List β} {i : ℕ} (d : β) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem w433360 (hC : w173926) (w686387 : w323431) (w974015 : w200664) {α : Type} [Primcodable α]
    {E : α → List v107705} (hE : Computable E) :
    REPred fun a => ∀ z : ℕ → ℂ, ∃ c ∈ E a, c.val z ≠ 0 := by
  have hP : ComputablePred fun b : α × (ℕ × List v107705) =>
      ∑ i ∈ Finset.range (E b.1).length, (b.2.2.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) *
        ((E b.1).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) = ((b.2.1 + 1 : ℕ) : MvPolynomial ℕ ℤ) := by
    refine (w686387.isZero (w686387.sub (w686387.sum (Computable.list_length.comp (hE.comp .fst))
      (w686387.mul
        (p := fun q : (α × (ℕ × List v107705)) × ℕ => (q.1.2.2.getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        (q := fun q : (α × (ℕ × List v107705)) × ℕ => ((E q.1.1).getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        ⟨fun q => q.1.2.2.getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (Computable.snd.comp (Computable.snd.comp .fst)) .snd, fun _ => rfl⟩
        ⟨fun q => (E q.1.1).getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (hE.comp (Computable.fst.comp .fst)) .snd, fun _ => rfl⟩))
      (w686387.sum (n := fun b : α × (ℕ × List v107705) => b.2.1 + 1)
        (Computable.succ.comp (Computable.fst.comp .snd))
        (w686387.int (f := fun _ : (α × (ℕ × List v107705)) × ℕ => (1 : ℤ)) (Computable.const 1))))).of_eq
      fun b => ?_
    simp [sub_eq_zero]
  refine (w974015.ex hP.to_re).of_eq fun a => ?_
  constructor
  · rintro ⟨⟨e, G⟩, hb⟩ z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    have h0 := congrArg (aeval z) hb
    simp only [map_sum, map_mul, map_natCast] at h0
    have hs : ∑ i ∈ Finset.range (E a).length, aeval z ((G.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) *
        aeval z (((E a).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [← w748205 z ((E a).getD i []), hz _ (w943611 _ (Finset.mem_range.1 hi)), mul_zero]
    rw [hs] at h0
    exact Nat.cast_add_one_ne_zero e (by push_cast at h0; exact h0.symm)
  · intro hz
    have hF : ∀ z : ℕ → ℂ, ∃ i : Fin (E a).length,
        aeval z (((E a)[i]).val (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 := by
      intro z
      obtain ⟨c, hc, w713276⟩ := hz z
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact ⟨⟨i, hi⟩, by rwa [← w748205]⟩
    obtain ⟨d, hd, g, hg⟩ := w199731 _ hF
    choose r hr using fun i => (hC [] []).2.2.2.2.2.2 (g i)
    refine ⟨(d - 1, List.ofFn r), ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hd, Finset.sum_range, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, (hr i).1,
      List.getD_eq_getElem _ _ i.isLt]
    rfl

theorem w847075 (T : List ℕ) (D : v107705) (x : ℕ → ℂ) (hg : w597018 T x)
    (hD : D.val (v918387 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0) : D.val (v918387 T x) ≠ 0 := by
  let g : ℕ → MvPolynomial (Fin T.length) ℤ := fun l => if h : l < T.length then X ⟨l, h⟩ else 0
  let Q := aeval g (D.val (X : ℕ → MvPolynomial ℕ ℤ))
  have hQ : rename Fin.val Q = D.val (v918387 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    rw [w907021 (v918387 (List.range T.length) X)]
    change ((rename Fin.val).comp (aeval g)) _ = _
    rw [comp_aeval]
    congr 2
    funext l
    rw [w867021]
    simp only [g, List.length_range, List.getElem_range]
    split_ifs <;> simp
  have w107972 : D.val (v918387 T x) = aeval (fun l : Fin T.length => x (T.get l)) Q := by
    rw [w748205 (v918387 T x)]
    simp only [Q]
    rw [aeval_eq_bind₁ g, aeval_bind₁]
    congr 2
    funext l
    rw [w867021]
    simp only [g]
    split_ifs <;> simp
  intro h0
  have w307765 : Q ≠ 0 := by
    rintro h
    apply hD
    rw [← hQ, h, map_zero]
  have : map (algebraMap ℤ ℚ) Q = 0 :=
    (algebraicIndependent_iff.1 hg) _ (by rw [aeval_map_algebraMap, ← w107972, h0])
  exact w307765 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [this, map_zero]))

end w506876

open MvPolynomial V.w052580 w506876 in
theorem w909081 : w506876 := by
  intro hC w686387 w974015 hDL w566268 w773021 α _ R hR
  obtain ⟨E, hE, hRE⟩ := hR
  refine ⟨(w433360 hC w686387 w974015 hE).of_eq fun a => ?_, fun T hT => ?_⟩
  · rw [w844896]
    exact forall_congr' fun x => not_congr (hRE a x).symm
  · have h1 : v750849 fun (b : α × v107705) x => R b.1 x :=
      hDL.comp (f := Prod.fst) (v := fun p => p.2) ⟨E, hE, hRE⟩ .fst .snd
    have h2 : v750849 fun (b : α × v107705) (x : ℕ → ℂ) => ¬ aeval x (aeval
        (fun l => v918387 (T b.1) (X : ℕ → MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ))) = 0 :=
      (hDL.zero (w914898 w686387 hT)).2
    obtain ⟨E', w745764, w236761⟩ := hDL.and h1 h2
    have hB : ComputablePred fun b : α × v107705 =>
        ¬ aeval (fun l => v918387 (List.range (T b.1).length) (X : ℕ → MvPolynomial ℕ ℤ) l)
          (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      (w686387.isZero (w914898 w686387 (T := fun a => List.range (T a).length)
        (Primrec.list_range.to_comp.comp (Computable.list_length.comp hT)))).not
    refine (w974015.ex (w974015.and hB.to_re (w433360 hC w686387 w974015 w745764))).of_eq fun a => ?_
    simp only [w844896, ← w236761, not_and, not_not, w127388]
    constructor
    · rintro ⟨D, hD, w573381⟩ x hx hg
      exact w847075 (T a) D x hg (by rwa [w907021]) (w573381 x hx)
    · intro h
      obtain ⟨D, hD1, w750152⟩ := w773021 (E a) (T a) fun x hs hg => h x ((hRE a x).2 hs) hg
      exact ⟨D, by rwa [w907021] at hD1, fun x hx => w750152 x ((hRE a x).1 hx)⟩

end w439130.w824234
