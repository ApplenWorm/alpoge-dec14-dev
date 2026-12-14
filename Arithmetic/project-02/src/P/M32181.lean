import P.M46157
import P.M85140

noncomputable section

namespace w439130.w902588.w281130

open scoped Classical

theorem w797452 : w109521 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE w094007 w385405
  have w686387 := G.w482450
  have hMul := w686387.w633397
  have hK := w686387.w041664
  have w339905 : ∀ e : E, S.w224517 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have w621496 : ∀ β : S.w931005, S.w224517 β ∈ S.v259673 → β ∈ S.v259673 := fun β hb =>
    (w474164 S β).2 (fun h3 => ((w474164 S _).1 hb) (by rw [S.w460929, h3]))
  have w250838 : ∀ β ∈ S.v259673, M.par β ≠ 0 := by
    intro β hn h0
    obtain ⟨c0, hc0, -, h1⟩ := (hM.par β).2.2 hn
    rw [h0, zero_mul] at h1
    exact hc0 ((map_eq_zero_iff _ (algebraMap Ω F).injective).mp h1.symm)
  have v1 : ∀ β : S.w931005, M.v β.1 (M.par β) = 1 := by
    intro β
    refine (hM.tow398337.w978195 (hM.par β).1.2.1).2 fun h0 => ?_
    have := (hM.par β).2.1
    rw [h0, w877358.v511322] at this
    exact zero_ne_one this
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (w094007 e).w570589.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have w970366 : ∀ e : E, algebraMap Ω F (c e.1) ≠ 0 := fun e =>
    (map_ne_zero_iff _ (algebraMap Ω F).injective).mpr (hc e)
  have w917482 : ∀ e : E, (C e).m (C e).z = 1 := fun e => by
    rw [(w094007 e).coord]
    exact (w094007 e).mid.1.w995748
  have w022743 : ∀ e : E, (C e).red (C e).z = (C e).X.x := fun e => ((w094007 e).verts.frame ()).2
  have w058480 : ∀ e : E, (C e).X.x ≠ 0 := by
    intro e h0
    have := (C e).line.inf 0
    rw [map_zero, sub_zero, h0, w877358.v511322] at this
    simp at this
  have w375114 : ∀ (e : E) (c0 : Ω), M.par e.1 * M.par (S.w224517 e.1) = algebraMap Ω F c0 → b.1 (c0 / c e.1) < 1 := by
    intro e c0 h0
    have w055743 : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
    have h1 : b.1 c0 = M.v (S.w224517 e.1).1 (M.par e.1) * M.v (S.w224517 e.1).1 (M.par (S.w224517 e.1)) := by
      rw [← hM.ext (S.w224517 e.1).1 c0, ← h0, map_mul]
    have h2 : M.v (S.w224517 e.1).1 (M.par (S.w224517 e.1)) ≤ 1 := (hM.par (S.w224517 e.1)).1.2.1
    have h3 := (w094007 e).w570589.2 (hE _ e.2).1
    have h4 : b.1 c0 < b.1 (c e.1) := by
      rw [h1]
      calc _ ≤ M.v (S.w224517 e.1).1 (M.par e.1) * 1 := by gcongr
        _ = _ := mul_one _
        _ < _ := h3
    rw [map_div₀]
    exact (div_lt_one (pos_iff_ne_zero.mpr w055743)).mpr h4
  intro β'
  rcases w385405.cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
  · have hpo : p (S.w570199 C β) = M.par β := w385405.w570199 β
    by_cases h : β ∈ E
    · let e : E := ⟨β, h⟩
      have key : I.v801653.w224517 (S.w570199 C β) = S.v175610 C e none := I.head e
      have hs : ∀ x, (M.v955376 I sp p).Over x (S.w570199 C β) → M.Over x β := by
        intro x hx
        have h2 : (M.v955376 I sp p).Over x (S.v175610 C e none) := by
          rw [← key]
          rcases hx with h3 | h3
          · exact Or.inr (h3.trans (I.v801653.w460929 _).symm)
          · exact Or.inl h3
        exact ((w385405.cut e none x).1 h2).1
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.v494659 0 (p (S.w570199 C β))
        rw [hpo]
        exact (hM.par β).1.1 x (hs x hx)
      · show M.v β.1 (p (S.w570199 C β)) ≤ 1
        rw [hpo]
        exact (hM.par β).1.2.1
      · rw [key]
        show (C e).m (p (S.w570199 C β)) ≤ 1
        rw [hpo]
        exact (w094007 e).mid.2 _ (hM.par β).1
      · show β.2.v121985 (M.red β.1 (p (S.w570199 C β))) = 1
        rw [hpo]
        exact (hM.par β).2.1
      · refine ⟨c β, hc e, (w094007 e).w570589.1, ?_⟩
        rw [key]
        show p (S.w570199 C β) * p (S.v175610 C e none) = _
        rw [hpo, w385405.inf e, (w094007 e).coord]
        show M.par β * (M.par β / algebraMap Ω F (c β))⁻¹ = algebraMap Ω F (c β)
        have := w250838 β (hE β h).1
        have : algebraMap Ω F (c β) ≠ 0 := w970366 e
        field_simp
    · by_cases h' : S.w224517 β ∈ E
      · let e : E := ⟨S.w224517 β, h'⟩
        have key : I.v801653.w224517 (S.w570199 C β) = S.v175610 C e (some 0) := by
          have t := I.tail e
          simp only [e, S.w460929] at t
          exact t
        have hs : ∀ x, (M.v955376 I sp p).Over x (S.w570199 C β) → M.Over x β := by
          intro x hx
          have h2 : (M.v955376 I sp p).Over x (S.v175610 C e (some 0)) := by
            rw [← key]
            rcases hx with h3 | h3
            · exact Or.inr (h3.trans (I.v801653.w460929 _).symm)
            · exact Or.inl h3
          exact M.w506214.mp ((w385405.cut e (some 0) x).1 h2).1
        have hn : β ∈ S.v259673 := w621496 β (hE _ h').1
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.v494659 0 (p (S.w570199 C β))
          rw [hpo]
          exact (hM.par β).1.1 x (hs x hx)
        · show M.v β.1 (p (S.w570199 C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show (C e).m (p (S.w570199 C β)) ≤ 1
          rw [hpo]
          exact (w094007 e).mid.2 _ (by rw [M.w873980]; exact (hM.par β).1)
        · show β.2.v121985 (M.red β.1 (p (S.w570199 C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par β).2.2 hn
          have w918091 : M.par e.1 * M.par (S.w224517 e.1) = algebraMap Ω F c0 := by
            show M.par (S.w224517 β) * M.par (S.w224517 (S.w224517 β)) = _
            rw [S.w460929, mul_comm]
            exact h0
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), w375114 e c0 w918091, ?_⟩
          rw [key]
          show p (S.w570199 C β) * p (S.v175610 C e (some 0)) = _
          rw [hpo, w385405.fin e 0, map_zero, map_zero, sub_zero, (w094007 e).coord, map_div₀, ← mul_div_assoc]
          show M.par β * M.par (S.w224517 β) / _ = _
          rw [h0]
      · have key : I.v801653.w224517 (S.w570199 C β) = S.w570199 C (S.w224517 β) := I.keep β h h'
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn => ?_⟩
        · show x.v494659 0 (p (S.w570199 C β))
          rw [hpo]
          exact (hM.par β).1.1 x ((w385405.keep β h h' x).1 hx)
        · show M.v β.1 (p (S.w570199 C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show M.v (S.w224517 β).1 (p (S.w570199 C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.2
        · show β.2.v121985 (M.red β.1 (p (S.w570199 C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, w055743, h0⟩ := (hM.par β).2.2 ((w385405.nodes.1 β).1 hn)
          refine ⟨c0, hc0, w055743, ?_⟩
          rw [key]
          show p (S.w570199 C β) * p (S.w570199 C (S.w224517 β)) = _
          rw [hpo, w385405.w570199]
          exact h0
  ·
    have hn := (hE _ e.2).1
    have w137131 : ∀ l' : L, (C e).m ((C e).z - algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
      intro l'
      rw [(w094007 e).coord, ((w094007 e).mid.1 _).2]
      exact max_le le_rfl (b.v179990 l')
    have w618022 : ∀ x, M.Over x e.1 → x.v494659 0 (C e).z := by
      intro x hx
      have h1 : (C e).z = algebraMap Ω F (c e.1)⁻¹ * M.par e.1 := by
        rw [(w094007 e).coord, div_eq_mul_inv, ← map_inv₀, mul_comm]
      rw [h1]
      have := x.w058150 hMul (x.w133803 hK (c e.1)⁻¹) ((hM.par e.1).1.1 x hx)
      rwa [zero_add] at this
    rcases l with _ | l'
    ·
      have key : I.v801653.w224517 (S.v175610 C e none) = S.w570199 C e.1 := by
        show I.w224517 (S.v175610 C e none) = S.w570199 C e.1
        rw [← I.head e, I.w460929]
      have hpn : p (S.v175610 C e none) = (C e).z⁻¹ := w385405.inf e
      have w562026 : (C e).z⁻¹ = algebraMap Ω F (c e.1) * (M.par e.1)⁻¹ := by
        rw [(w094007 e).coord, inv_div, div_eq_mul_inv]
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.v494659 0 (p (S.v175610 C e none))
        obtain ⟨hx1, hx2⟩ := (w385405.cut e none x).1 hx
        have hout := ((w094007 e).out x hx1).1 hx2
        have w112245 := (hM.par e.1).1.1 x hx1
        have w961853 : x.val (M.par e.1) ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hout
          simp at hout
        have ho := (x.v385516 w686387 (w250838 _ hn) w112245).1 w961853
        rw [hpn, w562026]
        have := x.w058150 hMul (x.w133803 hK (c e.1)) (x.w981085 w686387 (w250838 _ hn) ho)
        rwa [zero_add] at this
      · show (C e).m (p (S.v175610 C e none)) ≤ 1
        rw [hpn, map_inv₀, w917482, inv_one]
      · rw [key]
        show M.v e.1.1 (p (S.v175610 C e none)) ≤ 1
        rw [hpn, w562026, map_mul, map_inv₀, v1, inv_one, mul_one, hM.ext]
        exact (w094007 e).w570589.1.le
      · show ((C e).pt none).v121985 ((C e).red (p (S.v175610 C e none))) = 1
        rw [hpn]
        have := (w094007 e).verts.w675989 (i := ()) (w917482 e)
        change (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ at this
        rw [this, w022743, w877358.w926864 _ hMul (w058480 e)]
        have h1 := (C e).line.inf 0
        rw [map_zero, sub_zero] at h1
        rw [h1]
        rfl
      · refine ⟨c e.1, hc e, (w094007 e).w570589.1, ?_⟩
        rw [key]
        show p (S.v175610 C e none) * p (S.w570199 C e.1) = _
        rw [hpn, w385405.w570199, (w094007 e).coord]
        have := w250838 _ hn
        have := w970366 e
        field_simp
    · by_cases hl : l' = 0
      · subst hl
        have key : I.v801653.w224517 (S.v175610 C e (some 0)) = S.w570199 C (S.w224517 e.1) := by
          show I.w224517 (S.v175610 C e (some 0)) = S.w570199 C (S.w224517 e.1)
          rw [← I.tail e, I.w460929]
        have hpn : p (S.v175610 C e (some 0)) = (C e).z := by
          rw [w385405.fin e 0, map_zero, map_zero, sub_zero]
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.v494659 0 (p (S.v175610 C e (some 0)))
          rw [hpn]
          exact w618022 x ((w385405.cut e (some 0) x).1 hx).1
        · show (C e).m (p (S.v175610 C e (some 0))) ≤ 1
          rw [hpn, w917482]
        · rw [key]
          show M.v (S.w224517 e.1).1 (p (S.v175610 C e (some 0))) ≤ 1
          rw [hpn, (w094007 e).coord, map_div₀, hM.ext]
          have w055743 : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
          exact ((div_lt_one (pos_iff_ne_zero.mpr w055743)).mpr ((w094007 e).w570589.2 hn)).le
        · show ((C e).pt (some 0)).v121985 ((C e).red (p (S.v175610 C e (some 0)))) = 1
          rw [hpn, w022743]
          have h1 := (C e).line.fin 0 0
          rw [map_zero, sub_zero, if_pos rfl] at h1
          exact h1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par e.1).2.2 hn
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), w375114 e c0 h0, ?_⟩
          rw [key]
          show p (S.v175610 C e (some 0)) * p (S.w570199 C (S.w224517 e.1)) = _
          rw [hpn, w385405.w570199, (w094007 e).coord, map_div₀, div_mul_eq_mul_div, h0]
      · have hnn : S.v175610 C e (some l') ∉ I.v801653.v259673 := fun hn' => by
          rcases (w385405.nodes.2 e (some l')).1 hn' with h3 | h3 <;> simp_all
        have hpn : p (S.v175610 C e (some l')) = (C e).z - algebraMap Ω F (algebraMap L Ω l') := w385405.fin e l'
        have key : I.v801653.w224517 (S.v175610 C e (some l')) = S.v175610 C e (some l') := I.free e l' hl
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn' => absurd hn' hnn⟩
        · show x.v494659 0 (p (S.v175610 C e (some l')))
          rw [hpn]
          exact x.w305260 hMul w686387.w252861 (w618022 x ((w385405.cut e (some l') x).1 hx).1)
            (x.w133803 hK (algebraMap L Ω l'))
        · show (C e).m (p (S.v175610 C e (some l'))) ≤ 1
          rw [hpn]
          exact w137131 l'
        · rw [key]
          show (C e).m (p (S.v175610 C e (some l'))) ≤ 1
          rw [hpn]
          exact w137131 l'
        · show ((C e).pt (some l')).v121985 ((C e).red (p (S.v175610 C e (some l')))) = 1
          have hc1 : (C e).m (algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
            rw [(w094007 e).verts.ext () _]
            exact b.v179990 l'
          have := (w094007 e).verts.w286203 (i := ()) (w917482 e).le hc1
          change (C e).red ((C e).z - _) = (C e).red (C e).z - (C e).red _ at this
          rw [hpn, this, w022743]
          have h2 := (w094007 e).verts.w369072 () l'
          change (C e).red _ = _ at h2
          rw [h2]
          have h1 := (C e).line.fin l' l'
          rw [if_pos rfl] at h1
          exact h1

end w439130.w902588.w281130
