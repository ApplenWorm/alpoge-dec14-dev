import P.M36065
import P.M49711

noncomputable section

namespace w439130.w902588.w281130

open Module
open scoped NNReal Classical

theorem w336822 : w563231 := by
  intro G K hI L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ c C hc l a e e₁ e₂ he he₁ he₂
  have hC := G.w482450
  have hR := G.w246212.mean L Ω t hB
  have hV := hM.tow398337
  have hW := hc.verts
  have w806244 := (K.w672110 L Ω F t hB X b).2
  have g1 := fun i => (w806244 S M.tow815563 hV i).2.1
  have g2 := (w806244 _ _ hW ()).2.1
  obtain ⟨w629876, w693794, w487900, -⟩ := K.coord L Ω F t hB X b S M hM β
  obtain ⟨w633870, w485342, -⟩ := K.clear L Ω F t hB X b S M hM β
  have hc0 : c ≠ 0 := by
    rintro rfl
    simpa using hc.w570589.2 hβ
  have w697155 : algebraMap Ω F c ≠ 0 := (map_ne_zero _).mpr hc0
  have hbc : b.1 c ≠ 0 := (map_ne_zero _).mpr hc0
  have ha : a ≠ 0 := by
    rintro rfl
    simp at he
  have hx0 : M.par β ≠ 0 := fun h => by simp [h] at w487900
  obtain ⟨w538510, hx1, hx2⟩ := hM.par β
  obtain ⟨c0, w614570, -, hxy⟩ := hx2 hβ
  have hy1 := (K.coord L Ω F t hB X b S M hM (S.w224517 β)).2.2.1
  have hy0 : M.par (S.w224517 β) ≠ 0 := fun h => by simp [h] at hy1
  have hz : w549286 b.1 C.m C.z := hc.coord ▸ hc.mid.1
  have hfr : C.red C.z = C.X.x := (hW.frame ()).2
  let P : w877358 L (C.v801653.K ()) := C.pt l
  let φ : F → ℤ := fun a => v248950 (fun x => M.Over x β ∧ C.τ x = l) a - (C.v508934.o Ω () P a +
    (if l = none then M.tow815563.o Ω β.1 β.2 a else 0) +
    if l = some 0 then M.tow815563.o Ω (S.w224517 β).1 (S.w224517 β).2 a else 0)
  have key : ∀ (ξ : Ω) (r : L), b.1 (ξ / c - algebraMap L Ω r) < 1 →
      C.v508934.o Ω () P (M.par β - algebraMap Ω F ξ) = if l = none then -1 else if l = some r then 1 else 0 := by
    intro ξ r hr
    have hb : b.1 (ξ / c) ≤ 1 := by
      have := b.1.map_add_le hr.le (b.v179990 r)
      rwa [sub_add_cancel] at this
    have e1 : c⁻¹ • (M.par β - algebraMap Ω F ξ) = C.z - algebraMap Ω F (ξ / c) := by
      rw [hc.coord, Algebra.smul_def, map_inv₀, map_div₀]
      field_simp
    have e2 : C.m (C.z - algebraMap Ω F (ξ / c)) = 1 := by rw [(hz _).2, max_eq_left hb]
    have w694113 : C.red (C.z - algebraMap Ω F (ξ / c)) = C.X.x - algebraMap L C.K r := by
      have h1 := hW.w286203 (i := ()) (f := C.z) (f' := algebraMap Ω F (ξ / c)) hz.w995748.le ((hz.w214752 _).le.trans hb)
      have h2 := hW.w692426 (i := ()) (b.v179990 r) hr
      exact h1.trans (congrArg₂ (· - ·) hfr h2)
    have w033666 := hW.w134389 hC hR P (c := c⁻¹) (a := M.par β - algebraMap Ω F ξ) (by rw [e1]; exact e2)
    rw [e1] at w033666
    have w574061 : C.v508934.o Ω () P (M.par β - algebraMap Ω F ξ) = (C.pt l).v121985 (C.X.x - algebraMap L C.K r) :=
      w033666.trans (congrArg _ w694113)
    rw [w574061]
    rcases l with _ | l
    · simpa using C.line.inf r
    · simpa using C.line.fin l r
  obtain ⟨e0, k, m, u, he0, -, hm, hu, rfl, -⟩ := K.factor L Ω F t hB X b S M hM β a ha
  have main := w509462 φ ?_ he0 hx0 hu.v915263 k m ?_ (.inr ?_) ?_ ?_
  · rw [← hV.w134389 hC hR _ he₁, ← hV.w134389 hC hR _ he₂]
    have := hW.w134389 hC hR P he
    exact (sub_eq_zero.mp main).trans (by rw [this])
  · intro a a' ha ha'
    simp only [φ, w681236 hC _ ha ha', hV.w614318 hC hR (g1 _) _ ha ha', hW.w614318 hC hR g2 P ha ha']
    split_ifs <;> ring
  · simp only [φ, hV.w695162 hC hR _ he0, hW.w695162 hC hR P he0,
      w726318 fun x _ => hC.w041664 _ _ x e0 he0]
    simp
  · have h1 := key 0 0 (by simp)
    rw [map_zero, sub_zero] at h1
    have h2 := hV.w614318 hC hR (g1 _) (S.w224517 β).2 hx0 hy0
    rw [hxy, hV.w695162 hC hR _ w614570, hV.w374573 hC hR _ hy1, (hM.par (S.w224517 β)).2.1] at h2
    have w617143 := w726318 (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => w485342 hβ x hx.1
    simp only [φ, h1, hV.w374573 hC hR _ w487900, hx1, w617143]
    rcases l with _ | l
    · simp
    · split_ifs <;> first | omega | contradiction
  · have u1 := hu.2 β (.inl rfl)
    have w780697 := hu.2 (S.w224517 β) (.inr rfl)
    have h1 := (hI L Ω F t hB X b S M hM β c C.m hc0 hc.w570589 hc.mid).1 u hu.w228450
    rw [β.2.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (c := 1) (by simpa using u1.2), map_one] at h1
    have h2 := hW.w597071 hC hR g2 P (a := algebraMap Ω F 1) (a' := u) (by simpa [v468098.v508934] using h1)
    rw [hW.w695162 hC hR P one_ne_zero] at h2
    have w617143 := w726318 (p := fun x => M.Over x β ∧ C.τ x = l) fun x hx => (hu.1 x hx.1).1
    simp only [φ, h2, hV.w374573 hC hR _ u1.1, hV.w374573 hC hR _ w780697.1, β.2.w990165 hC u1.2,
      (S.w224517 β).2.w990165 hC w780697.2, w617143]
    simp
  · intro ξ hξ
    have hmid := hm ξ hξ
    obtain ⟨d1, d2, -⟩ := w633870 ξ hmid
    have w713276 : M.par β - algebraMap Ω F ξ ≠ 0 := fun h => by simp [h] at d1
    have w218222 : ξ ≠ 0 := by
      rintro rfl
      simpa using hmid.2 hβ
    refine ⟨w713276, ?_⟩
    obtain ⟨y, ⟨hy, hyv⟩, w003997⟩ := w693794 ξ hmid
    have w617143 : v248950 (fun x => M.Over x β ∧ C.τ x = l) (M.par β - algebraMap Ω F ξ) = if C.τ y = l then 1 else 0 := by
      rw [w340256 _ _ {y}, Finset.sum_singleton]
      · have := (w629876 y hy).2
        rw [hyv] at this
        simp [hy, this]
      · intro x hx h0
        refine Finset.mem_singleton.mpr (w003997 x ⟨hx.1, ?_⟩)
        have r1 := w538510.1 x hx.1
        have r2 := x.w133803 hC.w041664 ξ
        have w080042 := (x.v385516 hC w713276 (x.w305260 hC.w633397 hC.w252861 r1 r2)).not.mpr h0
        rw [not_not, x.v701206 hC r1 r2, x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526] at w080042
        exact sub_eq_zero.mp w080042
    have w727708 : M.par β - algebraMap Ω F ξ - algebraMap Ω F (-ξ) = M.par β := by simp
    have w538570 := hV.w597071 hC hR (g1 _) (S.w224517 β).2 (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
      (by rw [w727708, hV.ext, Valuation.map_neg]; exact hmid.2 hβ)
    rw [hV.w695162 hC hR _ (neg_ne_zero.mpr w218222)] at w538570
    simp only [φ, w617143, w538570, hV.w374573 hC hR _ d1, d2, hx1]
    rcases hτ : C.τ y with _ | r
    · have hlt := (hc.out y hy).mp hτ
      rw [hyv] at hlt
      have w978027 := hc.mid.1.w576592 hc0 0
      rw [map_zero, sub_zero, map_zero, max_eq_left zero_le] at w978027
      have w179563 := hW.w597071 hC hR g2 P (a := algebraMap Ω F (-ξ)) (a' := M.par β - algebraMap Ω F ξ)
        (by rw [w727708, hW.ext, Valuation.map_neg]; exact w978027.le.trans_lt hlt)
      rw [hW.w695162 hC hR _ (neg_ne_zero.mpr w218222)] at w179563
      rw [w179563]
      rcases l with _ | l <;> simp
    · rw [key ξ r (hyv ▸ (hc.dir y hy r).mp hτ)]
      rcases l with _ | l
      · simp
      · simp [eq_comm]

end w439130.w902588.w281130
