import P.M01945
import P.M89380
import P.M44677
import P.M49711

noncomputable section

namespace w439130.w893729.w135607.v193216

open Module w902588 v425721 v234420 v999155 w848704 Filter

variable {g s M N : ℕ}

theorem w189047.v288891 (w654577 : v425721.v602443) (w130284 : w483365) {K : Type} [Field K] (z : w189047 K g s M) :
    w540363 ⊤ (fun τ => (z.map τ.φ).w273849 τ.v) ∧ w540363 ⊤ (fun τ => (z.map τ.φ).w468718 τ.v) ∧
      w540363 ⊤ fun τ => (z.map τ.φ).v498322 τ.v := by
  have al := w654577.alg K ⊤
  have w097175 := w654577.mon K ⊤
  have tr := w654577.trop K ⊤
  have hw (w) := (w130284 K ⊤).1 s M w z.b z.ξ (fun _ => trivial) fun _ => trivial
  have hc {r : ℕ} (A A' : Matrix (Fin r) (Fin M) K) (x j) : w851393 ⊤ fun τ => v054026 (A.map τ.φ) (A'.map τ.φ) x j :=
    al.det _ _ (w793779.w969088 _ _ _ (fun _ _ => al.atom _ trivial) fun _ => al.atom _ trivial)
  have hu {r : ℕ} (A : Matrix (Fin r) (Fin M) K) (w x) :
      v174850 ⊤ fun τ => v482476 τ.v (A.map τ.φ) (wt τ.v (z.map τ.φ).b (z.map τ.φ).ξ w) x :=
    w097175.inv _ (w097175.sup _ _ fun j => w097175.mul _ _ (w097175.atom _ (hc A A x j)) (hw w j))
  exact ⟨tr.neg _ (tr.log _ (w654577.mat K _ ⊤ _ (fun τ => z.V₁.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 1)).1),
    tr.neg _ (tr.log _ (w654577.mat K _ ⊤ _ (fun τ => z.V₂.map τ.φ) _ (fun _ _ => al.atom _ trivial) (hw 2)).1),
    tr.max _ _ tr.zero (tr.neg _ (tr.log _ (w097175.sup _ _ fun a => w097175.mul _ _
      (w654577.mat K _ ⊤ _ (fun τ => (z.map τ.φ).row.submatrix a id) _ (fun _ _ => al.mul _ _ (al.sub _ _
        (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _)) (al.mul _ _ (hc _ _ _ _) (hc _ _ _ _))) (hc _ _ _ _)) (hw 32)).1
      (w097175.prod _ _ _ fun _ _ => w097175.mul _ _ (w097175.mul _ _ (hu _ _ _) (hu _ _ _)) (hu _ _ _)))))⟩

section Base

variable (k : w032377) (w944720 : w671344) (w654577 : v425721.v602443) (sp : v234420.v602443) (re : v703907) (w613781 : v819083) (w899098 : v185394)
  {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] {t : Ω} (hB : v696127 L t)
  {D : w885523 Ω F g s M} (h : D.w619450 N)
include k w944720 w654577 sp re w613781 w899098 hB h

theorem w147386 (β : w267866 L t) : D.w939384.v498322 (w691979 β.1) ≤ delta L D.X β.1 := by
  have hg : 2 ≤ w236986 Ω F := h.w236986 ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  refine max_le (Real.sInf_nonneg ?_) (le_of_forall_pos_le_add fun η hη => ?_)
  · rintro _ ⟨S, M', hm, -, rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun γ hγ =>
      ((k.model.coord L Ω F t hB D.X β S M' hm.pre γ).2.2.2 hγ).1.le) zero_le_two
  have := hB.char
  have hu : w691979 β.1 (N.factorial : Ω) = 1 := by
    have := β.2.1 (N.factorial : L) (Nat.cast_ne_zero.mpr N.factorial_ne_zero)
    rw [map_natCast] at this
    simp [w650715, this]
  have w962180 {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) (f : Fin r → F) (hf : ∀ i, f i ∈ D.X.R w 0) (a : Fin r → Ω) :
      w225675 (w691979 β.1) (w479701 D.Q f) (wt (w691979 β.1) D.w939384.b D.w939384.ξ w) a = w460837 D.X w β.1 (∑ i, a i • f i) :=
    (((w613781 Ω F D.X s D.b h.branch N w M D.Q r f h0 (h.w253013.mono h1) h.w623496 hf).2.2 (w691979 β.1)).2 (w251884 _) hu a).symm.trans
      (w944720 L Ω F t hB D.X β hg s D.b h.branch w h0 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf i)))
  obtain ⟨r, e, he, hon⟩ := (k.w614348 L Ω F t hB hg C 32 (by omega)).1.1 β
  obtain rfl : r = dim g 32 := by
    rw [← v885827.v596929 hon he, ← h.w236986, hC]
    exact (sp.dim Ω F D.X 32 hg).2.2 (by omega)
  obtain ⟨γ, h0, h1, h2⟩ := w899098 L Ω F t hB hg C β _ e η hη he hon
  rw [v861911.ν] at hon
  rw [hC] at he hon h1 h2
  have hmem (i) : e i ∈ D.X.R (32 : ℕ) 0 := he.le (Submodule.subset_span ⟨i, rfl⟩)
  have h3 : w085440 (w691979 β.1) (w479701 D.Q e) (wt (w691979 β.1) D.w939384.b D.w939384.ξ 32) = 1 := by
    refine ((w654577.w316019 Ω _ _ (w691979 β.1) _ _ (w251884 _) fun j =>
      (h.w822969 _ w613781 (by omega) le_rfl j).imp fun _ h => h.2).2 fun a => ?_).1
    rw [w962180 (by omega) le_rfl e hmem]
    exact (congrArg _ (hon a)).trans (by rw [Finset.sup_univ_eq_ciSup, NNReal.coe_iSup]; rfl)
  have h4 := h.w201854 (w691979 β.1) k.w482450 re w613781 w654577.w581994 (w251884 _) (fun i => ∑ j, γ i j • e j) fun i => by
    obtain ⟨n, c, q, h5, w911673⟩ := h2 i
    refine ⟨n, c, q, fun l => ⟨?_, (h5 l).2⟩, w911673⟩
    obtain ⟨_, ⟨a, ha, a', ha', rfl⟩, c, hc, e⟩ := (h5 l).1
    obtain ⟨a, rfl⟩ := w818449 h.p ha.1
    obtain ⟨a', rfl⟩ := w818449 h.p ha'.1
    obtain ⟨c, rfl⟩ := w818449 h.q hc.1
    exact ⟨a, a', c, (w962180 (by omega) (by omega) _ (v359387.v509008 h.p) a).trans_le ha.2,
      (w962180 (by omega) (by omega) _ (v359387.v509008 h.p) a').trans_le ha'.2,
      (w962180 (by omega) (by omega) _ (v359387.v509008 h.q) c).trans_le hc.2, e⟩
  rw [((w613781 Ω F D.X s D.b h.branch N 32 M D.Q _ e (by omega) h.w253013 h.w623496 hmem).2.1 _ γ).1,
    ((w654577.w581994 Ω _ _ (w479701 D.Q e)).2 (w691979 β.1) _ fun j => (h.w123263 _ w613781 (by omega) le_rfl j).le).1, h3, mul_one] at h4
  exact (neg_le_neg (Real.log_le_log ((w691979 β.1).pos h0) h4)).trans h1

theorem w281695 (no : w845019) (w170323 : v262492) (w596062 : w791292) (hs : v114827 fun β : w267866 L t => D.w939384.v498322 (w691979 β.1)) :
    0 ≤ (4 - 5 * g : ℤ) * v463997 (fun β : w267866 L t => D.w939384.w273849 (w691979 β.1)) +
      (g : ℤ) * v463997 (fun β : w267866 L t => D.w939384.w468718 (w691979 β.1)) +
      (0 : ℤ) * v463997 (fun β : w267866 L t => D.w939384.v498322 (w691979 β.1)) ∧
    0 ≤ (-(2 * g + 1) : ℤ) * v463997 (fun β : w267866 L t => D.w939384.w273849 (w691979 β.1)) +
      (2 * g + 1 : ℤ) * v463997 (fun β : w267866 L t => D.w939384.w468718 (w691979 β.1)) +
      (1 - g : ℤ) * v463997 (fun β : w267866 L t => D.w939384.v498322 (w691979 β.1)) := by
  have hg : 2 ≤ w236986 Ω F := h.w236986 ▸ h.two
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  have w222759 := k.w246212.mean L Ω t hB
  have neg (ψ : w267866 L t → ℝ) (hψ : v114827 ψ) : v463997 (fun β => -ψ β) = -v463997 ψ :=
    show v463997 (-ψ) = _ by simpa using w222759.w327158.smul (-1) ψ hψ
  obtain ⟨n1, w570428, -⟩ := no L Ω F t hB hg C
  obtain ⟨m1, -, w066881⟩ := k.w439052 L Ω F t hB hg C
  obtain ⟨v1, v2⟩ := w170323 L Ω F t hB hg C s N 1 M _ D.b D.Q D.f₁ (hC ▸ h.branch) one_pos (hC ▸ h.w253013.mono (by omega))
    (hC ▸ h.w623496) (hC ▸ h.one) n1 _ fun _ => rfl
  obtain ⟨w247127, w187560⟩ := w170323 L Ω F t hB hg C s N 2 M _ D.b D.Q D.f₂ (hC ▸ h.branch) two_pos (hC ▸ h.w253013.mono (by omega))
    (hC ▸ h.w623496) (hC ▸ h.w098123) (k.w614348 L Ω F t hB hg C 2 le_rfl).1 _ fun _ => rfl
  have e1 : v463997 (fun β : w267866 L t => D.w939384.w273849 (w691979 β.1)) = C.la := by
    have := neg _ v1
    rw [v2, neg_neg, Nat.cast_one, w570428, hC] at this
    exact this
  have e2 : v463997 (fun β : w267866 L t => D.w939384.w468718 (w691979 β.1)) = C.la + C.w488808 := by
    have := neg _ w247127
    rw [w187560, neg_neg, Nat.cast_ofNat, w066881 2 le_rfl, hC] at this
    exact this.trans (by push_cast; ring)
  have w694113 : v463997 (fun β : w267866 L t => D.w939384.v498322 (w691979 β.1)) ≤ C.v426578 := by
    have s1 : v114827 fun β : w267866 L t => -D.w939384.v498322 (w691979 β.1) := w222759.map₂ (fun a _ => -a) _ _ (by simp) hs hs
    have := w222759.w327158.nonneg _ (w222759.map₂ (fun a b => a + b) _ _ (by simp) m1 s1) fun β => by
      have := w147386 k w944720 w654577 sp re w613781 w899098 hB h β
      rw [← hC] at this
      exact sub_nonneg.mpr this
    have h2 := w222759.w327158.add _ _ m1 s1
    rw [neg _ hs] at h2
    exact sub_nonneg.mp (this.trans_eq h2)
  have x := w596062 L Ω F t hB hg C
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast h.two
  have hk : C.v426578 = 12 * C.la - C.w488808 := by rw [v861911.w488808]; ring
  simp only [h.w236986] at x
  rw [hk] at w694113
  rw [e1, e2]
  push_cast
  exact ⟨by linarith, by nlinarith⟩

end Base

theorem w712182 (cl : w325526) (re : v703907) (w613781 : v819083) (w723876 : w775258) (w991681 : w165880) (sp : v234420.v602443) (w788783 : w208598)
    {K : Type} [Field K] [Algebra w687479 K] [w030724 w687479 K] {D : w885523 w687479 K g s M} (h : D.w619450 N)
    (v : AbsoluteValue w687479 ℝ) (w573381 : IsNonarchimedean v) {y : ℝ} (hy : v820467 g v D.X D.b N y) : y ≤ D.w939384.v498322 v := by
  have pt {w r : ℕ} (h0 : 0 < w) (h1 : w ≤ 32) {f : Fin r → K} (hf : v359387 D.X w f) (x : w415338 r M) : ∃ c,
      v482476 v (w479701 D.Q f) (wt v D.w939384.b D.w939384.ξ w) x = v c ∧ ∑ i, (c • v179057 (w479701 D.Q f) x) i • f i ∈ D.X.R w 0 ∧
        w303889.w300491 v D.X D.b N w (∑ i, (c • v179057 (w479701 D.Q f) x) i • f i) := by
    obtain ⟨c, c1, c2⟩ := w442971 v (w479701 D.Q f) (h.w822969 v w613781 h0 h1) x
    refine ⟨c, c1, w005155 hf _, fun Q hQ => ?_⟩
    by_cases hb : Q.val D.X.x ∈ Set.range D.b
    · obtain ⟨l, hl⟩ := hb
      have : ⨅ l, v (Q.val D.X.x - D.b l) = 0 := le_antisymm
        ((ciInf_le (Set.finite_range _).bddBelow l).trans (by simp [hl])) (Real.iInf_nonneg fun _ => v.nonneg _)
      simp [this, h0.ne']
    · obtain ⟨j, rfl⟩ : Q ∈ Set.range D.Q := h.w623496 ▸ ⟨hQ.1, hb, hQ.2⟩
      rw [(h.w131679 cl re hf _ j).1.2]
      exact c2 j
  choose c c1 c2 using pt (by omega) (by omega) h.p
  choose c' w915672 w905775 using pt (by omega) (by omega) h.q
  have h1 : D.w939384.w641148 v ≤ (Real.exp y)⁻¹ := by
    refine Real.iSup_le (fun a => ?_) (by positivity)
    have h2 := hy (fun i => (_, _, _)) fun i => ⟨c2 (a i).1, c2 (a i).2.1, w905775 (a i).2.2⟩
    have h3 : (w479701 D.Q fun i => D.v778588 (c (a i).1 • v179057 D.w939384.B (a i).1) (c (a i).2.1 • v179057 D.w939384.B (a i).2.1)
        (c' (a i).2.2 • v179057 D.w939384.C (a i).2.2)) =
        Matrix.diagonal (fun i => c (a i).1 * c (a i).2.1 * c' (a i).2.2) * D.w939384.row.submatrix a id := by
      ext i j
      rw [Matrix.diagonal_mul, w479701, Matrix.of_apply, w885523.w944933]
      exact ((h.w079444 cl re (a i) j).smul cl _).2
    have h4 := w991681 w687479 K D.X s D.b h.branch N 32 M D.Q _ _ (by omega) h.w253013 h.w623496 (fun i => h.w431925 re
      (c (a i).1 • v179057 D.w939384.B (a i).1) (c (a i).2.1 • v179057 D.w939384.B (a i).2.1) (c' (a i).2.2 • v179057 D.w939384.C (a i).2.2)) v
    rw [h3] at h4
    replace h4 := h4.trans (((w723876 w687479 _ _ _).2 v _ fun j => (h.w123263 v w613781 (by omega) le_rfl j).le).1 _)
    rw [← one_div, le_div_iff₀' (Real.exp_pos y)]
    refine le_of_eq_of_le (congrArg _ (Eq.trans ?_ h4.symm)) h2
    rw [Matrix.det_diagonal, map_prod, mul_comm]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    rw [map_mul, map_mul, ← c1, ← c1, ← w915672]
    rfl
  have h5 := Real.log_le_log (h.w047835 v cl re w613781 w723876 sp w788783 w573381) h1
  rw [Real.log_inv, Real.log_exp] at h5
  exact le_max_of_le_right (by linarith)

end w439130.w893729.w135607.v193216
