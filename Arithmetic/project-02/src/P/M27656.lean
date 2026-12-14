import P.M40265

namespace w439130.w902588.v581810

open scoped Classical NNReal

theorem w146773 : w079343 := by
  intro cl w222759 co lo w072722 rc w293067 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf
  have le := fun i => hM.w107538 i a (fun c => by rw [hI.lift c, hM.ext]; exact hI.log c) (hI.size i)
  have w107538 := fun i => (w293067 L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).1
  have reg : ∀ y ∉ D, ∀ h, y.v494659 0 h → y.v494659 0 (a h) := fun y hy h =>
    (((lo Ω F X d a hI.lift).2 y _ (y.w768506 cl.w477299)).2.1 (hI.w045661.2 y hy) h).1
  have w246440 := fun β : S.w931005 => co L _ (S.X _) β.2 (w840902 M β) (hM.par β).2.1
  have w538610 : ∀ x ∈ D, ∀ j, w623087 b.1 (x.v010477 (w481399 M x) j (a (w481399 M x))) ((M.sp x).2.v010477 (w840902 M (M.sp x)) j
      (w947302 M a (M.sp x).1 * (S.X _).D (w840902 M (M.sp x)))) := fun x hx j => by
    obtain ⟨-, -, h1, h2, h3, -⟩ := rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)
    have := h3 _ ((le _ _).trans h1.le) (fun y hy e => reg y (fun w492350 => hy (hI.marks.1 w492350 hx e)) _
      (y.w305260 cl.w633397 cl.w252861 ((hM.par _).1.1 y (Or.inl e)) (y.w133803 cl.w041664 _))) j
    rwa [w107538 _ _ h1.le, h2] at this
  have node : ∀ β ∈ S.v259673, a (M.par β) / M.par β ∈ M.v129527 β ∧
      M.red β.1 (a (M.par β) / M.par β) = w840902 M β ^ (-1 : ℤ) * (w947302 M a β.1 * (S.X _).D (w840902 M β)) := by
    intro β hβ
    obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, w888094⟩ := mul_ne_zero_iff.1 (hc ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have v1 : ∀ i, M.v i (a (M.par β) / M.par β) ≤ 1 := fun i => by
      rw [map_div₀]
      exact div_le_one_of_le₀ (le i _) (by simp)
    refine ⟨⟨fun y hy => ?_, v1 _, v1 _⟩, ?_⟩
    · have w492350 : y ∉ D := fun h => hI.marks.2.1 y h (hy.elim (· ▸ hβ) (· ▸ S.w093545.2 hβ))
      have h1 := (hM.par β).1.1 y hy
      have h2 := (y.w428718 w888094).1 ((hM.par (S.w224517 β)).1.1 y (M.w506214.2 hy))
      have h3 := cl.w633397 Ω F y _ _ p0 w888094
      rw [hc, cl.w041664 Ω F y c c0] at h3
      have h4 := (y.w428718 p0).1 h1
      simpa [div_eq_mul_inv] using y.w058150 cl.w633397 (reg y w492350 _ h1) (y.w981085 cl p0 (by omega))
    · rw [hM.tow398337.w902229 ((le _ _).trans (hM.par β).1.2.1) (w222759.coord L Ω F t ht X b S M hM.pre β).2.2.1,
        w107538 _ _ (hM.par β).1.2.1, zpow_neg_one, div_eq_inv_mul, w840902]
  have val : ∀ β ∈ S.v259673, ∀ y, M.Over y β →
      w623087 b.1 (y.val (a (M.par β) / M.par β)) (w919816 S (w947302 M a) (w840902 M) β) := fun β hβ y hy => by
    obtain ⟨h1, h2⟩ := hM.value β _ (node β hβ).1
    have := h2 y hy
    rwa [(w246440 β).2.2.2.2.2.2.1 _ h1, (node β hβ).2, (w246440 β).2.2.1] at this
  refine ⟨fun β => ⟨(hM.par β).2.1, ?_⟩, fun x hx => w538610 x hx 1, fun β hβ c hc => ?_⟩
  · split_ifs with c1 c2
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 c1
      refine ((w246440 _).2.2.2.2.1 _ _).2 fun l hl => (w538610 x hx l).v633342 ?_
      rw [((co Ω F X x _ (hI.w045661.1 x hx).1).2.2.2.2.1 _ _).1 (hI.w045661.1 x hx).2 l hl]
      simp [w623087]
    · refine ((w246440 _).2.2.2.2.1 _ _).2 fun l hl => ?_
      have := ((w246440 _).2.2.2.2.1 _ _).1 (hM.value β _ (node β c2).1).1 (l - 1) (by omega)
      rw [(node β c2).2, (w246440 β).2.2.1] at this
      simpa using this
    · rw [w840902, ← w107538 _ _ (hM.par β).1.2.1]
      refine (hM.value β _ ⟨fun y hy => reg y (fun h => c1 (Finset.mem_image.2 ⟨y, h, ?_⟩)) _ ((hM.par β).1.1 y hy),
        (le _ _).trans (hM.par β).1.2.1, (le _ _).trans (hM.par β).1.2.2⟩).1
      exact hy.elim id fun h => h.trans (S.w104225.1 c2)
  · obtain ⟨y, hy⟩ := hM.w571671 β
    have hβ' := S.w093545.2 hβ
    have := (val β hβ y hy).add (val _ hβ' y (M.w506214.2 hy))
    obtain ⟨c', c0, -, hc'⟩ := (hM.par β).2.2 hβ
    obtain ⟨p0, w888094⟩ := mul_ne_zero_iff.1 (hc' ▸ (map_ne_zero (algebraMap Ω F)).2 c0)
    have e : a (M.par β) / M.par β + a (M.par (S.w224517 β)) / M.par (S.w224517 β) = algebraMap Ω F (d c / c) := by
      rw [map_div₀, ← hI.lift c, ← show _ = algebraMap Ω F c from hc, a.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    rwa [← y.v854966 cl.w633397 cl.w252861 cl.w041664 cl.w701526 ((node β hβ).1.1 y hy)
      ((node _ hβ').1.1 y (M.w506214.2 hy)), e, y.w154774 cl.w633397 cl.w252861 cl.w041664 cl.w701526] at this

end w439130.w902588.v581810
