import P.M45974
import P.M06217
import P.M08185
import P.M40265
import P.M85140

namespace w439130.w902588.v262029

open Module v581810
open scoped Classical NNReal

set_option linter.unusedVariables false

theorem w428264 (cl : w325526) (co : w186646) {L : Type} [Field L] {S : w753444 L} {z : ∀ β : S.w931005, S.K β.1}
    (hz : ∀ β : S.w931005, β.2.v121985 (z β) = 1) {β : S.w931005} {e : ℕ → S.K β.1} (he : w704041 (S.X β.1) 1 β.2 (z β) e) (j : ℕ)
    (γ : S.w931005) (i : ℕ) : w366237 S 1 z γ (w571971 i) (Pi.single β.1 (e (j + 1))) = if β = γ ∧ j + 1 = i then 1 else 0 := by
  obtain ⟨a, P⟩ := β
  obtain ⟨a', Q⟩ := γ
  by_cases h : a = a'
  · subst h
    simpa [w366237] using w192487 (S.X a) cl co (z := fun P => z ⟨a, P⟩) (fun P => hz ⟨a, P⟩) he j Q i
  · rw [w366237, Pi.single_eq_of_ne (Ne.symm h), if_neg fun c => h (congrArg Sigma.fst c.1), ← w399998 _ co (hz _),
      map_zero]

theorem w511120 (cl : w325526) (w222759 : w792033) {L : Type} [Field L] {S : w753444 L} {E : ∀ i, v211053 L (S.K i)}
    (hE : ∀ β ∈ S.v259673, E β.1 β.2 = 0) {f : ∀ i, S.K i} (hf : ∀ i, f i ∈ (S.X i).R 1 (E i)) : f ∈ S.w380327 1 E := by
  obtain ⟨-, w144888, ge, -⟩ := w222759.skel L S
  refine Submodule.subset_span ⟨fun i => w673854 _ cl 1 (fun P => ?_) (hf i), fun β hβ => ?_⟩
  · rw [Finsupp.add_apply, one_smul, w144888]
    split_ifs <;> omega
  · have a : ∀ γ ∈ S.v259673, γ.2.val (f γ.1 * S.gen γ ^ (1 : ℤ)) = 0 := fun γ hγ => by
      have : γ.2.v494659 1 (f γ.1 * S.gen γ) := γ.2.w826404 (by rw [w144888, if_pos hγ, hE γ hγ]; omega)
        (γ.2.w058150 cl.w633397 ((w183966 cl).1 (hf _) γ.2) (Or.inr (ge γ).2.ge))
      rw [zpow_one, (γ.2.v089108 cl (γ.2.w826404 zero_le_one this)).2 this]
    rw [a β hβ, a _ (S.w093545.2 hβ), mul_zero]

theorem w077402 (fl : w980313) (w283160 : w143733) (cc : v947285) (wi : v608917) (cl : w325526) (w222759 : w792033)
    (co : w186646) (la : w348560) (w341183 : w768047) (w833695 : w092274) (sg : w082038) {L ι : Type} [Field L] (S : w753444 L)
    {f : ∀ i, S.K i} {π : ι → S.w931005} {D : Finset ι} {z : ∀ β : S.w931005, S.K β.1} {N : ℕ} (hD : w539031 S π D)
    (hp : w039066 S f π D z N) : ∃ σ : L, ∀ n ≥ (1 : ℤ), ∀ (e : ι → ℕ → ∀ i, S.K i) (r : ℕ) (q : Fin r → ∀ i, S.K i) τ,
      w041631 L q (S.w380327 n 0) → ((∀ x ∈ D, w682837 S n (π x) z (e x)) ∨ n = 1 ∧ ∀ x ∈ D, ∀ j β i,
        w366237 S 1 z β (w571971 i) (e x (j + 1)) = if π x = β ∧ j + 1 = i then 1 else 0) → w496460 S n f π D z N e q τ →
      2 * τ = (w108676 n : L) * σ + ((n * (n - 1) : ℤ) : L) * ∑ β ∈ S.v259673, w919816 S f z β := by
  have := (S.w482450 S.pos.some).w734117
  let α : (∀ i, S.K i) → S.w931005 → ℤ → L := fun g β i => β.2.v010477 (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(w692588 (α 1) (α (x * f)) + w692588 (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := w833695 L S n z fun β => (hp β).1
  choose T hT w419095 using hT
  have sp : T f + T f = T 1 * T (x * f) - T (x * f) * T 1 + (T f * T x - T x * T f) :=
    LinearMap.ext fun g => funext fun i => by simpa [hT, w713079] using w221554.split la (S.X i) n (f i) (g i)
  have w456816 := fun β => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2
  have ta : w725249 (fun x i => Y.c (π x) i) (T f) n (fun x => α f (π x) 1) D N e q τ := by
    convert hτ using 1
    simp only [w496460, w725249, hY, hT, w919816, α]
  rcases he with he | ⟨rfl, he⟩
  · obtain ⟨Γ, w733344⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
    have := w341183 L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ w733344 (w419095 f) (w419095 1) (w419095 x) (w419095 (x * f)) sp
      (fun β i hi => w456816 β i (by convert hi)) ta
    simp only [w919816]
    push_cast at this ⊢
    linear_combination this / 6
  have w855738 : ∀ β g (j : ℕ), (∀ γ i, w366237 S 1 z γ (w571971 i) g = if β = γ ∧ j + 1 = i then 1 else 0) →
      Y.w455305 g = Finsupp.single (β, j + 1) 1 := fun β g j h =>
    Finsupp.ext fun y => by simp [w911996.w612512, hY, h, Finsupp.single_apply, Prod.ext_iff]
  have := w108386 fl w283160 cc wi ⟨hD.1, hq.1, fun g hg => hq.2.ge (w511120 cl w222759 (by simp) fun i =>
      (w183966 cl).2 fun P => (hG ⟨i, P⟩ 0 g).1 fun l hl => by
        rw [← show w571971 (-l - 1).toNat = l by rw [w571971]; omega]
        exact DFunLike.congr_fun hg (_, _)), fun i β j => ?_,
    fun β j => (w725036 _ cl co (hp β).1).elim fun e he => ⟨_, w855738 β _ j (w428264 cl co (fun β => (hp β).1) he j)⟩,
    fun x hx j => w855738 _ _ j (he x hx j), fun v => ?_⟩ (w419095 f) (w419095 1) (w419095 x) (w419095 (x * f)) sp
    (fun β i hi => w456816 β i (by
      by_cases c : β ∈ D.image π
      · simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
      · have : i < 0 := by simpa [c] using (by convert hi : i < if β ∈ D.image π then 1 - (N : ℤ) else 0)
        rw [if_neg c]
        split_ifs <;> omega)) ta
  · rw [show w108676 1 = 1 from rfl]
    push_cast
    linear_combination this / 6
  · refine (hG β _ _).2 ((w183966 cl).1 ((((w222759.skel L S).2.2.2.2.2.1 1 0 _ (by simp)).1
      (hq.2.le (Submodule.subset_span ⟨i, rfl⟩))).1 β.1) β.2) _ ?_
    simp only [Pi.zero_apply, add_zero, one_smul, (w222759.skel L S).2.1, w571971]
    split_ifs <;> omega
  · have : ∀ i, ∃ P, (⟨i, P⟩ : S.w931005) ∈ D.image π := fun i => by
      obtain ⟨x, hx, rfl⟩ := hD.2.2 i
      exact ⟨(π x).2, Finset.mem_image_of_mem _ hx⟩
    choose Q hQ using this
    exact (ap Q v).imp fun g hg y hy => hg y fun h => hy (by convert hQ y.1.1)

theorem w021514 (cl : w325526) (co : w186646) {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    {X : Frame k F} {x : w877358 k F} {z q : F} {m : ℤ} (hz : x.v121985 z = 1) (hq : q ∈ X.R 1 (Finsupp.single x m)) :
    v325187 X 1 z x (w571971 0) q = 0 := by
  obtain ⟨T, h1, h2⟩ := cl.w414093 k F X q
  rw [Finset.sum_eq_single x (fun P _ h => cl.w921809 k F X P q (by
    simpa [Finsupp.single_eq_of_ne h] using (w183966 cl).1 hq P)) (h1 x), (co k F X x z hz).2.2.2.2.2.2.2.2.2] at h2
  rwa [v325187, zpow_one]

theorem w698045 (cl : w325526) (w222759 : w792033) (w590779 : w738162) (co : w186646) (rc : w028753) (w384715 : w294616) :
    w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ x, M.sp x ∉ S.v259673 →
      (∀ y ∈ S.w380327 1 0, ∃ q ∈ X.R 1 0, w460837 X 1 b q ≤ 1 ∧ M.w785338 X 1 q = y) ∧
      ∃ e, w704041 X 1 x (w481399 M x) e ∧ (∀ j i, M.w393737 X 1 i (e j) ≤ 1) ∧ ∀ j β i,
        w366237 S 1 (w840902 M) β (w571971 i) (M.w785338 X 1 (e (j + 1))) = if M.sp x = β ∧ j + 1 = i then 1 else 0 := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM x hx
  obtain ⟨w617143, -, -, -, -, w305471⟩ := rc L Ω F t ht hg X b S M hM x hx
  have on := w384715 L Ω F t ht hg X b S M hM x hx
  refine ⟨fun y hy => ?_, ?_⟩
  · have le : S.w380327 1 0 ≤ S.w380327 1 (M.push (Finsupp.single x 1)) := Submodule.span_mono fun f hf =>
      ⟨fun i => w673854 _ cl 1 (fun P => by
        rw [Finsupp.add_apply, Finsupp.add_apply, w950225, w078182 _ ⟨i, P⟩]
        split_ifs <;> simp) (hf.1 i), hf.2⟩
    obtain ⟨q, hq, w573381, rfl⟩ := on 1 le_rfl y (le hy)
    have hq' : q ∈ X.R 1 0 := (w183966 cl).2 fun P => by
      by_cases c : P = x
      · subst c
        refine (w572447 X co w617143 1 0 q).2 fun l hl => (lt_or_eq_of_le (show l ≤ w571971 0 by rw [w571971]; omega)).elim
          (fun h => (w572447 X co w617143 1 _ q).1 ((w183966 cl).1 hq P) l (by simpa [w571971] using h))
          fun h => h ▸ w021514 cl co w617143 hq
      · simpa [Finsupp.single_eq_of_ne c] using (w183966 cl).1 hq P
    exact ⟨q, hq', (w522136 hM w590779 ht hg le_rfl hq' 1).2 w573381, rfl⟩
  obtain ⟨y, hy⟩ := w725036 (S.X _) cl co (hM.par (M.sp x)).2.1
  have sp := w428264 cl co (z := w840902 M) (fun β => (hM.par β).2.1) hy
  have ex : ∀ j : ℕ, ∃ q, q ∈ X.R 1 (Finsupp.single x (((j + 1 : ℕ) : ℤ) + 1)) ∧
      (∀ i, M.w393737 X 1 i q ≤ 1 ∧ M.w785338 X 1 q i = (Pi.single (M.sp x).1 (y (j + 1)) : ∀ i, S.K i) i) ∧
      ∀ i, v325187 X 1 (w481399 M x) x (w571971 i) q = if i = j + 1 then 1 else 0 := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    choose! e e1 e2 w694113 using ih
    obtain ⟨q, hq, w573381, hr⟩ := on (((j + 1 : ℕ) : ℤ) + 1) (by omega) (Pi.single (M.sp x).1 (y (j + 1))) (by
      rw [w950225]
      refine w511120 cl w222759 (fun β hβ => by rw [w078182, if_neg fun c : M.sp x = β => hx (c ▸ hβ)]) fun i => ?_
      by_cases c : i = (M.sp x).1
      · subst c
        simpa using (hy (j + 1)).1
      · simp [Pi.single_eq_of_ne c])
    have w962180 := fun i => w305471 1 q (w573381 _) (fun y hy _ => by
      simpa [Finsupp.single_eq_of_ne hy] using (w183966 cl).1 hq y) (w571971 i)
    simp only [hr, sp, true_and] at w962180
    have n1 : w623087 b.1 (v325187 X 1 (w481399 M x) x (w571971 (j + 1)) q)⁻¹ (1 : L) := by
      simpa [w623087] using v619529.w680621 b.1 (by simpa [w623087] using w962180 (j + 1))
    have c0 : v325187 X 1 (w481399 M x) x (w571971 (j + 1)) q ≠ 0 := fun h => by simp [w623087, h] at n1
    refine ⟨(v325187 X 1 (w481399 M x) x (w571971 (j + 1)) q)⁻¹ • (q - ∑ l ∈ Finset.range j, v325187 X 1 (w481399 M x) x (w571971 (l + 1)) q • e l),
      Submodule.smul_mem _ _ (sub_mem hq (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _
        (w673854 X cl 1 (Finsupp.single_le_single.2 ?_) (e1 l (by simpa using hl))))), fun i => ?_, fun i => ?_⟩
    · have := Finset.mem_range.1 hl
      omega
    · have a1 := w452376 hM (Finset.range j) (g := fun _ => 0) fun l hl => by
        simpa [(Finset.mem_range.1 hl).ne'] using w755185 hM (w962180 (l + 1)) (e2 l (by simpa using hl) i).1
      have a2 := w926232 hM (w573381 i) a1.1
      simpa [a2.2, a1.2, hr] using w755185 hM n1 a2.1
    · rw [← w399998 X co w617143 1 (w571971 i), map_smul, map_sub, map_sum, Finset.sum_congr rfl fun l hl => by
        rw [map_smul, w399998, w694113 l (by simpa using hl)], w399998]
      rcases i with _ | i
      · simp [w021514 cl co w617143 hq]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, add_left_inj, Finset.sum_ite_eq, Finset.mem_range]
      rcases lt_trichotomy i j with h | rfl | h
      · simp [h, h.ne]
      · simp [c0]
      · rw [if_neg h.not_gt, if_neg h.ne', sub_zero,
          (w572447 X co w617143 1 _ q).1 ((w183966 cl).1 hq x) (w571971 (i + 1)) (by rw [Finsupp.single_eq_same, w571971]; omega),
          mul_zero]
  choose e e1 e2 w694113 using ex
  refine ⟨fun j => j.casesOn 0 e, ?_, ?_, fun j β i => ?_⟩
  · rintro (_ | j)
    exacts [⟨zero_mem _, Or.inl ⟨rfl, rfl, rfl⟩⟩, ⟨e1 j, Or.inr (w694113 j)⟩]
  · rintro (_ | j) i
    exacts [by simp [w289150.w393737], (e2 j i).1]
  · rw [← sp, ← show M.w785338 X 1 (e j) = _ from funext fun i => (e2 j i).2]

def w256763 : Prop := w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ d a D N, Integral M b d a D N → Flat L b d →
  ∀ n ≥ (1 : ℤ), ∀ (e : w877358 Ω F → ℕ → F) (r : ℕ) (q : Fin r → F) τ, (∀ j, q j ∈ X.R n 0) →
    w430315 b (w460837 X n b) q → (∀ x ∈ D, w704041 X n x (w481399 M x) (e x) ∧ ∀ j i, M.w393737 X n i (e x j) ≤ 1) →
    w638679 X n a D (w481399 M) N e q τ → ∃ l, w623087 b τ l ∧
      w496460 S n (w947302 M a) M.sp D (w840902 M) N (fun x j => M.w785338 X n (e x j)) (fun j => M.w785338 X n (q j)) l

theorem w536561 : w325526 → w738162 → w186646 → w089938 → w174967 → w028753 → w925509 → w985426 → w256763 := by
  intro cl w590779 co lo w072722 rc w293067 w785338 L Ω F _ _ _ _ _ _ t ht hg X b S M hM d a D N hI hf n hn e r q τ hq hon he ⟨m, hm, hτ⟩
  have w107538 := fun i => (w293067 L Ω F t ht hg X b S M hM d a i hI.log hf hI.lift (hI.size i)).2 n
  have w168633 : ∀ j i, M.w393737 X n i (q j) ≤ 1 := fun j => (w522136 hM w590779 ht hg hn (hq j) 1).1 ((w927731 hon).1 j).le
  have w305471 : ∀ x ∈ D, ∀ h, (∀ i, M.w393737 X n i h ≤ 1) → (∀ y ∉ D, y.v494659 (-(n * X.K y)) h) → ∀ j,
      w623087 b.1 (v325187 X n (w481399 M x) x j (v056009 X n a h))
        (w366237 S n (w840902 M) (M.sp x) j (w713079 S n (w947302 M a) (M.w785338 X n h))) := fun x hx h w573381 hr j => by
    rw [← show M.w785338 X n (v056009 X n a h) = _ from funext fun i => (w107538 i h (w573381 i)).2]
    refine (rc L Ω F t ht hg X b S M hM x (hI.marks.2.1 x hx)).2.2.2.2.2 n _ (w107538 _ h (w573381 _)).1 (fun y hy e => ?_) j
    have w492350 : y ∉ D := fun w492350 => hy (hI.marks.1 w492350 hx e)
    exact (((lo Ω F X d a hI.lift).2 y _ (y.w768506 cl.w477299)).2.1 (hI.w045661.2 y w492350) h).2 n (hr y w492350)
  have w770535 := fun x hx j => w305471 x hx (q j) (w168633 j) fun y _ => by simpa using (w183966 cl).1 (hq j) y
  have tail := fun j i => w452376 hM (n := n) (i := i) D fun x hx => w452376 hM (Finset.range N) fun l _ =>
    w755185 hM (w770535 x hx j (w571971 l)) ((he x hx).2 l i)
  have m768693 : ∀ j j', ∃ l : L, w623087 b.1 (m j j') l := fun j j' => by
    refine ((w072722 L Ω F t ht hg X b S M hM).1 _).1 (((w927731 hon).2 (m j) j').trans ?_)
    rw [w522136 hM w590779 ht hg hn (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hq l)),
      ← sub_eq_iff_eq_add.2 (hm j)]
    exact fun i => (w926232 hM (w107538 i _ (w168633 j i)).1 (tail j i).1).1
  choose m' hm' using m768693
  refine ⟨_, ?_, Matrix.of m', fun j => funext fun i => ?_, rfl⟩
  · rw [hτ]
    refine (w766307 _ fun j _ => hm' j j).add (w766307 _ fun x hx => w766307 _ fun j _ =>
      (w305471 x hx _ ((he x hx).2 j) (fun y hy => ?_) _).v121055
        (((w785338 L Ω F t ht hg X b S M hM d a D N hI hf).2.1 x hx).mul (w793448 _)))
    have w713276 : y ≠ x := fun h => hy (h ▸ hx)
    simpa [Finsupp.single_eq_of_ne w713276] using (w183966 cl).1 ((he x hx).1 j).1 y
  · have hd := w452376 hM (n := n) (i := i) Finset.univ fun l _ => w755185 hM (hm' j l) (w168633 l i)
    have := (w735435 hM hd.1 (tail j i).1).2
    rw [hd.2, (tail j i).2, ← hm j, (w107538 i _ (w168633 j i)).2] at this
    simpa [Finset.sum_apply] using this

theorem w249309 (w590779 : w738162) (w072722 : w174967) : w381578 fun L Ω F _ _ _ _ _ _ X b S M => ∀ n ≥ (1 : ℤ),
    (∀ y ∈ S.w380327 n 0, ∃ q ∈ X.R n 0, w460837 X n b q ≤ 1 ∧ M.w785338 X n q = y) → ∀ (r : ℕ) (q : Fin r → F),
    Submodule.span Ω (Set.range q) = X.R n 0 → w430315 b (w460837 X n b) q →
      w041631 L (fun j => M.w785338 X n (q j)) (S.w380327 n 0) := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM n hn on r q hq hon
  have w693447 : ∀ j, q j ∈ X.R n 0 := fun j => hq ▸ Submodule.subset_span ⟨j, rfl⟩
  have w168633 : ∀ j i, M.w393737 X n i (q j) ≤ 1 := fun j =>
    (w522136 hM w590779 ht hg (by omega) (w693447 j) 1).1 ((w927731 hon).1 j).le
  have comb : ∀ (c : Fin r → Ω) (l : Fin r → L), (∀ j, w623087 b.1 (c j) (l j)) → ∀ i, _ := fun c l h i =>
    w452376 hM (n := n) (i := i) Finset.univ fun j _ => w755185 hM (h j) (w168633 j i)
  refine ⟨Fintype.linearIndependent_iff.2 fun l hl j => ?_, le_antisymm (Submodule.span_le.2 ?_) fun y hy => ?_⟩
  · refine (w812382 (b := b) (l j)).v633342 ?_
    rw [w623087, map_zero, sub_zero]
    refine ((w927731 hon).2 (fun j => algebraMap L Ω (l j)) j).trans_lt ?_
    rw [(w590779 L Ω F t ht hg X b S M hM).2.2.2.1 n (by omega) _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (w693447 l)), Finset.sup_lt_iff (by simp)]
    intro i _
    obtain ⟨h1, h2⟩ := comb _ l (fun j => w812382 _) i
    exact (hM.w156057 i _ h1).1 (h2.trans (by simpa [Finset.sum_apply] using congrFun hl i))
  · rintro _ ⟨j, rfl⟩
    simpa [w234658] using ((w590779 L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).1 _ (w693447 j) (w168633 j)
  · obtain ⟨s, hs, h1, rfl⟩ := on y hy
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (hq.ge hs)
    choose l hl using fun j => ((w072722 L Ω F t ht hg X b S M hM).1 _).1 (((w927731 hon).2 c j).trans h1)
    exact (Submodule.mem_span_range_iff_exists_fun L).2 ⟨l, funext fun i => by
      simpa [Finset.sum_apply] using (comb c l hl i).2.symm⟩

end w439130.w902588.v262029
