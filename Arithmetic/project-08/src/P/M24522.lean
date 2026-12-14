import P.M67108
import P.M39455
import P.M79067

noncomputable section
namespace w439130.w873140
open w357961 E E.w541061 E.w541061.w727035
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

private theorem w066484 {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem w288030 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

def w486619 (T : w673368) (w441847 : T.V → ℝ) (s : w816080) : List (w689164 (w588642 T)) := T.rules.flatMap fun r =>
  up T s true (v466245 w441847 r) :: (up T s true (v466245 w441847 r) ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true (v466245 w441847 r) ⊓ up T s false f.P, up T s true (v466245 w441847 r) ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]

variable {T : w673368} {w441847 : T.V → ℝ} {s : w816080} {m : ℕ}

theorem w272076 (h : v724991 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ w441847 r.z ∧ w441847 r.z ≤ T.k) {r : v922959 T.ι T.V}
    (hr : r ∈ T.rules) : (w667447.t r.z r.T (w441847 r.z) : w667447 T.ι T.V).v364617 T.k :=
  ⟨(show (w667447.t r.z r.T r.θ : w667447 T.ι T.V).v364617 T.k from (h.wf.rule r hr).1).1, hl r hr⟩

theorem w048371 (h : v724991 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ w441847 r.z ∧ w441847 r.z ≤ T.k) :
    (∀ x ∈ w486619 T w441847 s, x.v783589 (w588642.v364617 T m) ∧ w756867 x ≤ 35 * m ^ 3) ∧
    ((w486619 T w441847 s).map w756867).sum ≤ 35 * m ^ 3 ∧ ∀ r ∈ T.rules, up T s true (v466245 w441847 r) ∈ w486619 T w441847 s ∧
      (up T s true (v466245 w441847 r) ⊓ up T s false (r.K T.o)) ∈ w486619 T w441847 s ∧
      ∀ f ∈ r.pl, (up T s true (v466245 w441847 r) ⊓ up T s false f.P) ∈ w486619 T w441847 s ∧
        (up T s true (v466245 w441847 r) ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ w486619 T w441847 s := by
  have hk : T.k ≤ m := h.k
  have w804031 : ∀ r ∈ T.rules, (up T s true (v466245 w441847 r)).v783589 (w588642.v364617 T m) := fun r hr =>
    (w013403 T s m h r.z r.T _ (w272076 h hl hr)).mono fun _ ha => ha.1
  have w297358 : ∀ r ∈ T.rules, (up T s false (r.K T.o)).v783589 (w588642.v364617 T m) := fun r hr =>
    (w038118 T s m h _ (h.wf.rule r hr).2.1).mono fun _ ha => ha.1
  have w379963 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, (up T s false f.P).v783589 (w588642.v364617 T m) := fun r hr f hf =>
    (w038118 T s m h _ ((w831984 T h.wf r hr).2 f hf).1).mono fun _ ha => ha.1
  have w603377 : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      (up T s true (.atom (.t r.z {f.ϖ} r.θ))).v783589 (w588642.v364617 T m) := fun r hr f hf =>
    (w013403 T s m h r.z {f.ϖ} r.θ ((w826203 T h.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2).mono fun _ ha => ha.1
  have w264725 : ∀ x ∈ w486619 T w441847 s, x.v783589 (w588642.v364617 T m) := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact w804031 r hr
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w804031 r hr, w297358 r hr⟩
    obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w804031 r hr, w379963 r hr f hf⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w804031 r hr, w603377 r hr f hf⟩
    · simp at hx
  set c := 7 * m ^ 2
  have w974735 : ∀ (b : Bool) x, w756867 (up T s b x) ≤ c * w756867 x := fun b x => w750376 T s m h b x
  have w693142 : ∀ r ∈ T.rules,
      ((up T s true (v466245 w441847 r) :: (up T s true (v466245 w441847 r) ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
        [up T s true (v466245 w441847 r) ⊓ up T s false f.P, up T s true (v466245 w441847 r) ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          w756867).sum ≤ c * (3 * w756867 (r.K T.o)) := by
    intro r hr
    have hS1 : w756867 (up T s true (v466245 w441847 r)) ≤ c := by simpa [v466245, w756867] using w974735 true (v466245 w441847 r)
    have hK := w974735 false (r.K T.o)
    have w618899 : ((r.pl.flatMap fun f =>
        [up T s true (v466245 w441847 r) ⊓ up T s false f.P, up T s true (v466245 w441847 r) ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]).map
          w756867).sum ≤ (r.pl.map fun f => c * (w756867 f.P + 1 + 1 + 1)).sum := by
      refine w490251 _ _ _ r.pl fun f _ => ?_
      have h1 := w974735 false f.P
      have h2 : w756867 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) ≤ c := by simpa [w756867] using w974735 true (.atom (.t r.z {f.ϖ} r.θ))
      show w756867 (up T s true (v466245 w441847 r)) + w756867 (up T s false f.P) +
        (w756867 (up T s true (v466245 w441847 r)) + w756867 (up T s true (.atom (.t r.z {f.ϖ} r.θ))) + 0) ≤ _
      nlinarith
    have w240261 := (w831984 T h.wf r hr).1
    have htwo : (r.pl.map fun f => w756867 f.P + 1 + 1 + 1).sum ≤ (r.pl.map fun f => 2 * (w756867 f.P + 1)).sum :=
      v796463 _ _ r.pl fun f _ => by
        have := w357961.w560388.w779380.w548518 f.P
        omega
    rw [List.sum_map_mul_left] at w618899 htwo
    have e1 := Nat.mul_le_mul_left c htwo
    have e2 : c * w756867 (r.K T.o) = c + c * (r.pl.map fun f => w756867 f.P + 1).sum := by rw [w240261]; ring
    have e0 : w756867 (up T s true (v466245 w441847 r) ⊓ up T s false (r.K T.o)) =
        w756867 (up T s true (v466245 w441847 r)) + w756867 (up T s false (r.K T.o)) := rfl
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, e0]
    linarith
  have w446516 : ((w486619 T w441847 s).map w756867).sum ≤ 35 * m ^ 3 := by
    have h1 := w490251 _ w756867 (fun r => c * (3 * w756867 (r.K T.o))) T.rules w693142
    have h2 : (T.rules.map fun r => c * (3 * w756867 (r.K T.o))).sum = c * 3 * (T.rules.map fun r => w756867 (r.K T.o)).sum := by
      rw [← List.sum_map_mul_left]; simp [Nat.mul_assoc]
    have h3 := h.wf.size
    calc ((w486619 T w441847 s).map w756867).sum ≤ c * 3 * (T.rules.map fun r => w756867 (r.K T.o)).sum := h2 ▸ h1
      _ ≤ 7 * m ^ 2 * 3 * m := Nat.mul_le_mul_left _ (h3.trans hk)
      _ ≤ 35 * m ^ 3 := by ring_nf; omega
  refine ⟨fun x hx => ⟨w264725 x hx, (w015992 _ _ (List.mem_map_of_mem hx)).trans w446516⟩, w446516, ?_⟩
  intro r hr
  have mem : ∀ x, x ∈ (up T s true (v466245 w441847 r) :: (up T s true (v466245 w441847 r) ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
      [up T s true (v466245 w441847 r) ⊓ up T s false f.P, up T s true (v466245 w441847 r) ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]) →
      x ∈ w486619 T w441847 s := fun x hx => List.mem_flatMap.2 ⟨r, hr, hx⟩
  refine ⟨mem _ (List.mem_cons_self ..), mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), fun f hf => ⟨?_, ?_⟩⟩
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))
  · exact mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, by simp⟩)))

section
variable {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : w182208 T s m dp w ε)

theorem w532659 (hH : v724991 T s m) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w) {r : v922959 T.ι T.V} (hr : r ∈ T.rules)
    {f : w793557 T.ι T.V} (hf : f ∈ r.pl) (S : L.𝔏) :
    L.w899098 r f S (L.ev T false (r.K T.o)) ≤ dp r.z f.ϖ * (f.g * s.N) * (w919496.rel S (L.ev T false f.P) +
      w919496.rel S (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε := by
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set w589363 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, w723197⟩ := w831984 T hH.wf r hr
  obtain ⟨w348334, w279059⟩ := w723197 f hf
  have w595572 : w756867 f.P ≤ T.k := ((w826203 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have w384016 := w038118 T s m hH f.P w348334
  have w691526 := w038118 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨w279059, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have w240261 : w756867 (up T s false f.P) + w756867 (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := w750376 T s m hH false f.P
    have h2 := w750376 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : w756867 (w689164.atom (w439130.w667447.t T.o {f.ϖ} (f.g + r.θ)) : w689164 (w439130.w667447 T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * w756867 f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (w595572.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * w756867 f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.w699220 r hr f hf S (P ⊓ O) K
  have e2 := L.w101339 r hr f hf (P ⊓ O) K
  have w028000 : P ⊓ O ≤ K := (w531168 T s L.val r).2 f hf
  rw [show w919496.rel (P ⊓ O) K = 0 by simp [w919496.rel, inf_eq_left.mpr w028000], mul_zero] at e2
  have w694113 := L.w144267 r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have w033666 := L.w699220 r hr f hf S w589363 O
  have w574061 := L.w101339 r hr f hf S P
  have w727708 := L.w101339 r hr f hf S w589363
  have w586233 := w572507 (w810399 w734330) w637066 w013403 w038118 w750376 w831984 w826203 T s m dp w ε L hH hε hw r hr f hf
  have w734877 := w810399 w734330 T s m dp w ε L hε none _ _ w384016 w691526 w240261
  change L.w899098 r f S (P ⊓ O) ≤ L.w899098 r f S P + L.w899098 r f S O + L.io P O at w694113
  change L.io P O ≤ 3 * w * ε at w734877
  change L.w899098 r f S K ≤ c * (w919496.rel S P + w919496.rel S w589363) + 10 * w * ε
  rw [mul_add]
  linarith

theorem w638853 (hH : v724991 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ w441847 r.z ∧ w441847 r.z ≤ T.k) (hε : 0 ≤ ε) (hw : 14 * m ^ 3 ≤ w)
    {r : v922959 T.ι T.V} (hr : r ∈ T.rules) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * w919496.rel (L.ev T true (v466245 w441847 r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (w919496.rel (L.ev T true (v466245 w441847 r)) (L.ev T false f.P) +
        w919496.rel (L.ev T true (v466245 w441847 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum +
        14 * (m : ℝ) * (w : ℝ) * ε / s.N := by
  obtain ⟨-, -, w284538, -, -, hlen, -⟩ := w826203 T hH.wf T.k le_rfl r hr
  have hN := s.w161285
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.w098071
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have w293533 : 1 ≤ m := by exact_mod_cast hm1
  have w815056 := hH.k
  have w403753 : (up T s true (v466245 w441847 r)).v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T (some r.z) a) :=
    w013403 T s m hH r.z r.T _ (w272076 hH hl hr)
  have w753760 : (up T s false (r.K T.o)).v783589 (fun a => w588642.v364617 T m a ∧ w588642.v561655 T none a) :=
    w038118 T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have w735657 : w756867 (up T s true (v466245 w441847 r)) ≤ 7 * m ^ 2 := by
    simpa [v466245, w756867] using w750376 T s m hH true (v466245 w441847 r)
  have w241465 : w756867 (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := w750376 T s m hH false (r.K T.o)
    have h2 : w756867 (r.K T.o) ≤ m := w284538.trans w815056
    calc w756867 (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * w756867 (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have w676891 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right w293533 (by norm_num)
  have w240261 : w756867 (up T s true (v466245 w441847 r)) + w756867 (up T s false (r.K T.o)) ≤ w := by omega
  have w469651 : ((up T s true (v466245 w441847 r)).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.w816080.v036057 T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.w816080.M T.dep s : w689164 (w588642 T)).eval L.val ⊓ L.val (G.w816080.v036057 T.dep s r.ω r.γ)) ⊔
        (G.w816080.v129527 T.dep s : w689164 (w588642 T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (w531168 T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (w303509 T s L.val true (v466245 w441847 r)) (w303509 T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have w753540 : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      w919496.rel (L.ev T true (v466245 w441847 r)) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.w899098 r f (L.ev T true (v466245 w441847 r)) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true (v466245 w441847 r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.w060706 r hr _ _ (w403753.mono fun _ h => h.1) (w753760.mono fun _ h => h.1) (w403753.mono fun _ h => h.2)
      (w753760.mono fun _ h => h.2) w240261
      (fun β => (w303509 T s L.val true (v466245 w441847 r)).trans (w525536 T s L.val β)) w469651
  have hTS : -((3 * (w756867 (up T s true (v466245 w441847 r)) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true (v466245 w441847 r)) :=
    w734330 T s m dp w ε L (some r.z) _ w403753 (by omega)
  have hTK : -((3 * (w756867 (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    w734330 T s m dp w ε L none _ w753760 (by omega)
  have w218946 : (w756867 (up T s true (v466245 w441847 r)) : ℝ) + w756867 (up T s false (r.K T.o)) ≤ w := by exact_mod_cast w240261
  have w784412 : -L.Ψ (some r.z) (L.ev T true (v466245 w441847 r)) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right w218946 hε
    nlinarith
  have w309070 : (r.pl.map fun f => L.w899098 r f (L.ev T true (v466245 w441847 r)) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (w919496.rel (L.ev T true (v466245 w441847 r)) (L.ev T false f.P) +
        w919496.rel (L.ev T true (v466245 w441847 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := w066484 r.pl (fun f => L.w899098 r f (L.ev T true (v466245 w441847 r)) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (w919496.rel (L.ev T true (v466245 w441847 r)) (L.ev T false f.P) +
        w919496.rel (L.ev T true (v466245 w441847 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := w532659 L hH hε hw hr hf (L.ev T true (v466245 w441847 r))
        linarith
    rwa [w288030] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact w288030 _ _ _
  rw [hC] at w753540
  have w653227 : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans w815056
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have w060879 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right w653227 hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have w157548 : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, w157548]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      w919496.rel (L.ev T true (v466245 w441847 r)) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      w919496.rel (L.ev T true (v466245 w441847 r)) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

theorem w812591 {𝒲 : List (w689164 (w588642 T))} (hε : 0 ≤ ε) (hw : ∀ x ∈ 𝒲, w756867 x ≤ w) {p : ℕ} [Fact p.Prime]
    [NeZero p] {W : w080701.w630197 p} (ζ : w075803.w745122 W T.n) (σ : ℝ)
    (E : G.w536022 T.dep → w080701.w131897 → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ)
    (hy : ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0)
    (w388331 : L.w784696 T 𝒲 ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))))
    (b b' : Bool) (u u' : w689164 (w667447 T.ι T.V)) (h₁ : up T s b u ∈ 𝒲) (h₂ : (up T s b u ⊓ up T s b' u') ∈ 𝒲) :
    |w919496.rel (L.ev T b u) (L.ev T b' u') - w919496.rel (G.w634623 s ζ E σ y' u) (G.w634623 s ζ E σ y' u')| ≤
      2 * (w * ε) := by
  have w240261 : ∀ x ∈ 𝒲, (w756867 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw x hx) hε
  have e₁ := le_trans (w388331 _ h₁) (w240261 _ h₁)
  have e₂ := le_trans (w388331 _ h₂) (w240261 _ h₂)
  rw [w992396 T s p W ζ σ E y' hy b u, w992396 T s p W ζ σ E y' hy b' u']
  exact le_of_le_of_eq (w436355 (L.ev T b u) (L.ev T b' u') _ _ (w * ε) (w * ε) e₁ e₂) (two_mul _).symm
end

theorem w807575 {Q : ℕ} {J : ℝ} (hH : v724991 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ w441847 r.z ∧ w441847 r.z ≤ T.k)
    (w632629 : 0 ≤ J) (hF : w991226 T s m Q J (w486619 T w441847 s)) : w285098 T w441847 s m Q J := by
  have hT := hH.wf
  intro M hM w354958
  obtain ⟨q, hq, w780477, w423175, w566506⟩ := hF M hM w354958
  have w281186 : 0 < J := w433755 q J hq w632629 w423175
  refine ⟨q, hq, w780477, w423175, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := w566506 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, w062196, w169809, hU, w934649, w205544, w418967⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, w062196, w169809, hU, w934649, w205544, fun y' hy' => ?_⟩
  have h0 := w732879 T _ J q y e p y' hT hV hy'
  obtain ⟨w264725, -, hmem⟩ := w048371 hH hl
  have key := w812591 L (by positivity) (fun x hx => (w264725 x hx).2) ζ σ E y' h0 (w418967 y' hy')
  have w350140 := w077100 T _ J q y e hT w281186 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have w693142 := w638853 L hH hl (by positivity) (by omega) hr
  obtain ⟨-, -, -, w528902, w369475, hlen, w618899⟩ := w826203 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ w439130.v023688 (y r.z f.ϖ) / J * f.g ∧ w439130.v023688 (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have w860464 := w350140 r hr f hf
    have h2' := w618899 f hf
    refine ⟨mul_nonneg w860464.1 h2'.1, ?_⟩
    have := mul_le_mul w860464.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨w819175, hC⟩ := w483629 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨m₁, m₂, m₃⟩ := hmem r hr
  have ht := w915868 r.pl (fun f => w439130.v023688 (y r.z f.ϖ) / J * f.g)
    (fun f => w919496.rel (L.ev T true (v466245 w441847 r)) (L.ev T false f.P))
    (fun f => w919496.rel (L.ev T true (v466245 w441847 r)) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => w919496.rel (G.w634623 s ζ E σ y' (v466245 w441847 r)) (G.w634623 s ζ E σ y' f.P))
    (fun f => w919496.rel (G.w634623 s ζ E σ y' (v466245 w441847 r)) (G.w634623 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (w919496.rel (L.ev T true (v466245 w441847 r)) (L.ev T false (r.K T.o)))
    (w919496.rel (G.w634623 s ζ E σ y' (v466245 w441847 r)) (G.w634623 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    (key _ _ _ _ m₁ m₂) (fun f hf => ⟨key _ _ _ _ m₁ (m₃ f hf).1, key _ _ _ _ m₁ (m₃ f hf).2⟩) w693142
  have he := w739605 T.k m _ r.γ s.N hk hH.k hH.w098071 w819175 hC w528902 w369475
  rw [sub_zero]
  exact ht.trans (add_le_add le_rfl he)

theorem w062420 {A : v746865} {d : v622112 A} {S : w143928 d T.n} {b C Q : ℕ} {J t : ℝ}
    (pre : w816080.v930451 S b C J t (100 * m ^ 3)) (hH : v724991 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ w441847 r.z ∧ w441847 r.z ≤ T.k)
    (w632629 : 0 ≤ J) (tol : (100 * m ^ 3) ^ 12 ≤ Q) : w285098 T w441847 s m Q J :=
  have ok := w048371 hH hl
  w807575 hH hl w632629 (w363199 pre hH tol (fun x hx => (ok.1 x hx).1) ok.2.1)

end w439130.w873140
