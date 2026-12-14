import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w043430 : w386224 := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM hS μ w310890 μ1 hμ
  have sk := T.loc.skel L S
  have en : ∀ {β}, β ∈ S.w076362 ↔ β ∈ S.v259673 ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.w076362, S.val (S.w224517 β).1 = 2 ∧ S.w278090 β ∈ S.w076362 := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have d0 : ∀ β ∈ S.w076362, S.d (S.w224517 β).1 = 0 := fun β h =>
    (hS.2 _ (S.w093545.mpr (en.1 h).1)).mpr (by rw [S.w460929]; exact (en.1 h).2)
  have ne : ∀ β ∈ S.w076362, S.w224517 β ∉ S.w076362 := fun β h h' => by
    have := (en.1 h').2
    rw [d0 β h] at this
    exact lt_irrefl _ this
  obtain ⟨E, w926895, E2, -, -⟩ := w939607 S.w278090 S.w076362 (fun β h => (fa β h).2) (fun β h => (fb β h).2.2.1)
    (fun β h => (fb β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have hE : S.w469873 E := fun β h => ⟨(en.1 (w926895 h)).1, fun h' => ne β (w926895 h) (w926895 h')⟩
  have μb : b.1 μ ≠ 0 := (map_ne_zero _).mpr w310890
  have mid : ∀ β ∈ E, M.w698470 b.1 β μ := fun β h => ⟨μ1, fun hn => by
    have x1 := (T.loc.coord L Ω F t hB X b S M hM β).2.2.1
    have x0 : M.v (S.w224517 β).1 (M.par β) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
    exact not_le.mp fun h' => (hμ β hn).not_ge ((w240364 x0 μb).mpr h')⟩
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := T.w537204.insert L Ω F t hB X b S M hM E (fun _ => μ) hE mid
  obtain ⟨r1, -, r2⟩ := T.w537204.refined L Ω F S S₁ M M₁ e E new hE R
  have s1 := T.loc.skel L S₁
  let U : Set S₁.ι := e.ι '' {i | S.d i = 0}
  have w383021 : ∀ β : S.w931005, (e.up β).1 ∈ U ↔ S.d β.1 = 0 := fun β => by
    rw [e.fst]
    exact e.ι.injective.mem_set_image
  have w851666 : ∀ β ∈ E, new β ∉ U := fun β h ⟨i, _, hi⟩ => (R.w215328 β h).1 i hi
  have w396367 : ∀ β : S.w931005, S₁.d (e.up β).1 = S.d β.1 := fun β => by rw [e.fst, r1]
  have w732818 : ∀ β ∈ S.w076362, (e.up β).1 ∉ U := fun β h h' => (en.1 h).2.ne' ((w383021 β).1 h')
  have w456038 : ∀ β ∈ S.w076362, β ∉ E → S₁.w224517 (e.up β) = e.up (S.w224517 β) := fun β h h' =>
    R.keep β h' fun h'' => ne β h (w926895 h'')
  have w303567 : ∀ β ∈ S.w076362, β ∉ E → S₁.w278090 (e.up β) = S₁.w224517 (e.up (S.w224517 (S.w278090 β))) ∧
      S₁.w278090 (S₁.w224517 (e.up (S.w224517 (S.w278090 β)))) = e.up β := fun β h h' => by
    obtain ⟨f1, f2, -, w816711⟩ := fb β h
    have tt := (w816711 _ (S.w093545.mpr f1)).mpr (.inr rfl)
    have w187560 : S₁.val (S₁.w224517 (e.up β)).1 = 2 := by rw [w456038 β h h', e.fst, R.val, (fa β h).1]
    obtain ⟨-, -, w731638, w969539⟩ := s1.2.2.2.1 _ ((R.nodes β).mpr (en.1 h).1) w187560
    have : S₁.w278090 (e.up β) = S₁.w224517 (e.up (S.w224517 (S.w278090 β))) := by
      rcases (w969539 _ ((R.nodes _).mpr (S.w093545.mpr f1))).mp (by rw [w456038 β h h', e.fst, e.fst, tt]) with h2 | h2
      · exact (f2 (S.w818513 (e.up.injective (h2.trans (w456038 β h h'))))).elim
      · rw [h2, S₁.w460929]
    exact ⟨this, this ▸ w731638⟩
  have w864189 : ∀ β ∈ S.w076362, β ∉ E → S.w278090 β ∈ E := fun β h h' => by
    by_contra h2
    exact h' ((E2 β h).mpr h2)
  have cs : ∀ γ ∈ S₁.v259673, γ.1 ∉ U → (∃ β ∈ S.w076362, γ = e.up β) ∨
      ∃ β ∈ E, γ.1 = new β ∧ (γ = S₁.w224517 (e.up β) ∨ γ = S₁.w224517 (e.up (S.w224517 β))) := fun γ hγ h => by
    rcases R.all γ.1 with ⟨i, hi⟩ | ⟨β, hβ, hi⟩
    · obtain ⟨β, rfl⟩ := e.w069986 γ i hi.symm
      exact .inl ⟨β, en.2 ⟨(R.nodes β).mp hγ, (hS.1 _).1.lt_of_ne' fun h' => h ((w383021 β).2 h')⟩, rfl⟩
    · exact .inr ⟨β, hβ, hi.symm, ((r2 β hβ).2 γ hγ).mp hi.symm⟩
  have two : ∀ i ∈ U, w236986 L (S₁.K i) = 0 ∧ S₁.val i = 2 := by
    rintro _ ⟨i, hi, rfl⟩
    have w586492 := (hS.1 i).2 hi
    have := sk.1 i
    rw [hi, w586492] at this
    rw [e.w236986, R.val]
    exact ⟨w586492, by omega⟩
  have alt : ∀ γ ∈ S₁.v259673, γ.1 ∉ U → (S₁.d γ.1 = 0 ↔ 0 < S₁.d (S₁.next U γ).1) := fun γ hγ h => by
    rcases cs γ hγ h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, rfl | rfl⟩
    · refine iff_of_false (by rw [w396367]; exact (en.1 hβ).2.ne') (not_lt.mpr (le_of_eq ?_))
      by_cases h' : β ∈ E
      · rw [w753444.next, if_neg (by rw [(R.cut β h').1]; exact w851666 β h'), (R.cut β h').1, (r2 β h').1]
      · rw [w753444.next, if_pos (by rw [w456038 β hβ h']; exact (w383021 _).2 (d0 β hβ)), (w303567 β hβ h').1,
          (R.cut _ (w864189 β hβ h')).2, (r2 _ (w864189 β hβ h')).1]
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      rw [w753444.next, S₁.w460929, if_neg (w732818 β (w926895 hβ)), w396367]
      exact (en.1 (w926895 hβ)).2
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      have := (w303567 _ (fa β (w926895 hβ)).2 ((E2 β (w926895 hβ)).mp hβ)).2
      rw [(fb β (w926895 hβ)).2.2.1] at this
      rw [w753444.next, S₁.w460929, if_pos ((w383021 _).2 (d0 β (w926895 hβ))), this, w396367]
      exact (en.1 (fa β (w926895 hβ)).2).2
  have w144029 : S₁.v562112 := fun i => by
    rcases R.all i with ⟨j, rfl⟩ | ⟨β, hβ, rfl⟩
    · rw [r1, e.w236986]
      exact hS.1 j
    · exact ⟨(r2 β hβ).1.ge, fun _ => (R.w215328 β hβ).2.1⟩
  have ap : S₁.w355524 U := by
    rintro γ hγ ⟨i, hi, hi'⟩
    obtain ⟨β, rfl⟩ := e.w069986 γ i hi'.symm
    have n1 := (R.nodes β).mp hγ
    have w802905 : S.w224517 β ∈ S.w076362 := en.2 ⟨S.w093545.mpr n1, (hS.2 β n1).mp ((w383021 β).1 ⟨i, hi, hi'⟩)⟩
    by_cases h' : S.w224517 β ∈ E
    · have := (R.cut _ h').2
      rw [S.w460929] at this
      rw [this]
      exact w851666 _ h'
    · have := w456038 _ w802905 h'
      rw [S.w460929] at this
      rw [← this, S₁.w460929]
      exact w732818 _ w802905
  refine ⟨S₁, M₁, U, h₁, ⟨fun i h => ⟨(two i h).1, .inr (two i h).2⟩, ap, fun γ hγ h _ h' => ?_⟩,
    fun i h => (two i h).2, w144029, alt, fun γ hγ γ' hγ' w713276 h1 h2 h3 => ?_, fun γ hγ => ?_⟩
  · have := alt γ hγ fun h2 => ap γ hγ h2 h
    rw [w753444.next, if_pos h, h'] at this
    rcases (w144029 γ.1).1.lt_or_eq with h3 | h3
    · exact h3.ne' (this.mpr h3)
    · exact (this.mp h3.symm).ne h3
  · rcases cs γ hγ h2 with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, h4⟩
    · exact ((en.1 hβ).2.ne' (w396367 β ▸ h3)).elim
    · have a1 := w732818 β (w926895 hβ)
      have a2 := (w383021 _).2 (d0 β (w926895 hβ))
      rcases ((r2 β hβ).2 γ' hγ').mp (h1 ▸ hi) with h5 | h5 <;> rcases h4 with h4 | h4
      · exact (w713276 (h4.trans h5.symm)).elim
      · rw [h4, h5, S₁.w460929, S₁.w460929]
        exact iff_of_true a2 a1
      · rw [h4, h5, S₁.w460929, S₁.w460929]
        exact iff_of_false a1 (not_not.mpr a2)
      · exact (w713276 (h4.trans h5.symm)).elim
  · obtain ⟨n1, w570428⟩ := Finset.mem_filter.mp hγ
    have hU : γ.1 ∉ U := by
      rintro ⟨i, hi, hi'⟩
      rw [← hi', r1, hi] at w570428
      exact lt_irrefl _ w570428
    rcases cs γ n1 hU with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, -⟩
    · by_cases h' : β ∈ E
      · rw [if_neg (by rw [(R.cut β h').1]; exact w851666 β h'), w289150.v725453, (R.cut β h').1, R.par]
        have := (hm β h').1.w576592 w310890 0
        rw [map_zero, sub_zero, map_zero] at this
        rw [this, max_eq_left zero_le]
      · rw [if_pos (by rw [w456038 β hβ h']; exact (w383021 _).2 (d0 β hβ)), w289150.v725453, w456038 β hβ h', e.fst, e.v, R.par]
        exact hμ β (en.1 hβ).1
    · rw [hi, (r2 β hβ).1] at w570428
      exact (lt_irrefl _ w570428).elim

end w439130.w893729.Loc
