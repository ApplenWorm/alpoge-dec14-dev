import P.M73019
import P.M58052
import P.M34828

set_option autoImplicit false
noncomputable section
namespace w872068.w338631
open MvPolynomial Filter w848704 w957154.A w419881.w688233 w419881.w351627
open w056723.w437932 (w430761 w381933 w488775)
open w419881 (w779472 w585076 w999032)
section
variable {ι κ α : Type}
def w823596 (n : ℕ) (T : Set (κ → ℂ)) (x : κ → ℂ) : Prop := (∃ A : v921748 κ, A.totalDegree ≤ n ∧ (∀ y ∈ T, eval y A = 0) ∧ eval x A ≠ 0) ∨ ∃ S, w779472 n T S ∧ (∃ y, y ∈ S) ∧ w419881.w346320 n (insert x S)

theorem snd (w812138 : w585076) [Fintype κ] {c : ℕ} {T : Set (κ → ℂ)} (h : ∀ x, ∃ n ≤ c, w823596 n T x) : w488775 c T := by
  intro x hx P hP
  obtain ⟨n, l, ⟨A, a, b, d⟩ | ⟨S, ⟨B, -, e⟩, ⟨y, hy⟩, i⟩⟩ := h x
  · exact (d (hx A (a.trans l) b)).elim
  · by_contra o
    have s : S ⊆ T := fun z hz => (e.le hz).1
    have : y = x := funext fun k => by
      rcases (w812138 _ n _ i).2 P (X k - C (x k)) (by
        rintro z (rfl | hz)
        · simp
        · simp [hP z (s hz)]) with u | u
      · exact (o (u x (.inl rfl))).elim
      · simpa [sub_eq_zero] using u y (.inr hy)
    exact o (this ▸ hP y (s hy))

theorem w724553 (P : Ideal (v921748 ι)) [P.IsPrime] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (y : ι → Ω), w955610.w001567 ℂ y = P := by
  let f : v921748 ι →ₐ[ℂ] FractionRing (v921748 ι ⧸ P) := (IsScalarTower.toAlgHom ℂ _ _).comp (Ideal.Quotient.mkₐ ℂ P)
  refine ⟨_, inferInstance, inferInstance, f ∘ X, Ideal.ext fun g => ?_⟩
  rw [w955610.w001567, ← aeval_unique f, RingHom.mem_ker]
  exact (IsFractionRing.to_map_eq_zero_iff (R := v921748 ι ⧸ P) (x := Ideal.Quotient.mk P g)).trans Ideal.Quotient.eq_zero_iff_mem

def w176785 : Prop := ∀ (κ : Type) [Fintype κ] (U Z : Set (κ → ℂ)), v556251 U Z → ∀ᶠ b in atTop, w779472 b U Z
theorem w619158 (dom : w390190) (w102498 : w999032) (cs : w176785) [Fintype ι] [Fintype κ] (π : κ → ι) (q : α → v921748 ι) (w : v921748 ι) (x : κ → ℂ) : ∀ᶠ n in atTop, w823596 n ((· ∘ π) '' w381933 q w) x := by
  by_cases h : x ∈ w430761 ((· ∘ π) '' w381933 q w)
  swap
  · simp only [w430761, Set.mem_ofPred_eq, not_forall] at h
    obtain ⟨A, a, b⟩ := h
    exact (eventually_ge_atTop A.totalDegree).mono fun n l => .inl ⟨A, l, a, b⟩
  let M : Submonoid (v921748 ι) := ⟨⟨{F | ∃ f : v921748 κ, eval x f ≠ 0 ∧ ∀ y ∈ w381933 q w, eval y F = 0 → eval (y ∘ π) f = 0}, fun ⟨f, a, b⟩ ⟨g, c, d⟩ =>
    ⟨f * g, by simp [a, c], fun y hy o => by
      rw [map_mul, mul_eq_zero] at o ⊢
      exact o.imp (b y hy) (d y hy)⟩⟩, 1, by simp, by simp⟩
  obtain ⟨P, hP, l, w732350⟩ := Ideal.exists_le_prime_disjoint (vanishingIdeal ℂ (w381933 q w)) M (Set.disjoint_left.2 fun F m ⟨f, a, b⟩ =>
    a (h f (by rintro _ ⟨y, hy, rfl⟩; exact b y hy (m y hy))))
  replace w732350 := Set.disjoint_left.1 w732350
  obtain ⟨Ω, _, _, y, rfl⟩ := w724553 P
  have d := dom ι κ Ω y (fun k => X (π k)) 1 (by simp)
  have e1 : (fun x : ι → ℂ => (eval x (1 : v921748 ι))⁻¹ • ev (fun k => X (π k)) x) = (· ∘ π) := by funext x k; simp [ev]
  have e2 : (fun k => aeval y (X (π k) : v921748 ι) / aeval y (1 : v921748 ι)) = y ∘ π := by funext k; simp
  rw [e1, e2] at d
  have pp : (w955610.w001567 ℂ (y ∘ π)).IsPrime := RingHom.ker_isPrime _
  have z : w381933 q w ∈ gen (w955610.w001567 ℂ y) := mem_iInf_of_mem w (mem_iInf_of_mem (fun m => w732350 m ⟨1, by simp, fun u hu o => (hu.2 o).elim⟩) fun u hu =>
    ⟨fun a => hu.1 (l fun v w573381 => w573381.1 a), hu.2⟩)
  have s : {u ∈ (· ∘ π) '' w381933 q w | ∀ A ∈ (w955610.w001567 ℂ (y ∘ π) : Set (v921748 κ)), eval u A = 0} ∈ gen (w955610.w001567 ℂ (y ∘ π)) :=
    inter_mem (d.2 ▸ image_mem_map z) (mem_iInf_of_mem 1 (mem_iInf_of_mem ((Ideal.ne_top_iff_one _).1 pp.1) fun u hu A m => hu.1 m))
  have nb : (gen (w955610.w001567 ℂ (y ∘ π))).NeBot := d.2 ▸ d.1.map _
  refine ((cs κ _ _ ⟨_, rfl⟩).and (w102498 κ _ _ pp ?_ (mem_of_superset s (Set.subset_insert x _)))).mono fun n o => .inr ⟨_, o.1, nb.nonempty_of_mem s, o.2⟩
  rintro u (rfl | hu) f m
  · by_contra o
    refine w732350 (a := rename π f) ?_ ⟨f, o, fun v _ k => by rwa [eval_rename] at k⟩
    change aeval y (rename π f) = 0
    rw [aeval_rename]; exact m
  · exact hu.2 f m

theorem v040221 {c : ℕ} {ι' κ' : Type} (f : ι ↪ ι') (s : κ → κ') (e : κ' → κ) (h : Function.LeftInverse e s) (π : κ → ι) (q : α → v921748 ι) (w : v921748 ι)
    (b : w488775 c ((· ∘ (f ∘ π ∘ e)) '' w381933 (fun a => rename f (q a)) (rename f w))) : w488775 c ((· ∘ π) '' w381933 q w) := by
  have m : ∀ z, z ∈ w381933 (fun a => rename f (q a)) (rename f w) ↔ z ∘ f ∈ w381933 q w := fun z => by simp only [w381933, Set.mem_ofPred_eq, eval_rename]
  have k : ∀ u : κ → ℂ, (u ∘ e) ∘ s = u := fun u => funext fun j => congrArg u (h j)
  intro x hx P hP
  have := b (x ∘ e) (fun A l o => by
    rw [← eval_rename]
    refine hx _ ((totalDegree_rename_le _ _).trans l) ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ : ∃ z : ι' → ℂ, z ∘ f = y := ⟨_, Function.extend_comp f.injective y 0⟩
    rw [eval_rename]
    exact o _ ⟨z, (m z).2 hy, rfl⟩) (rename s P) (by
    rintro _ ⟨z, hz, rfl⟩
    rw [eval_rename]
    exact hP _ ⟨_, (m z).1 hz, (k _).symm⟩)
  rwa [eval_rename, k] at this
end

abbrev w689164 (n : ℕ) := Fin n → Option (Fin n)
abbrev w611616 (n : ℕ) := w689164 n × w689164 n ⊕ w689164 n ⊕ Fin n
def w687485 {n : ℕ} (v : w611616 n → ℂ) (π : Fin n → Fin n) : Set (Fin n → ℂ) := (· ∘ π) '' w381933 (fun w => v752736 fun w' => v (.inl (w, w'))) (v752736 ((v ∘ .inr) ∘ .inl))
def w775528 {n : ℕ} (b : ℕ) (v : w611616 n → ℂ) : Prop := ∀ π, w823596 b (w687485 v π) ((v ∘ .inr) ∘ .inr)
section
variable (K : w032377) (E : w419881.v801397.w362864) {Γ : w632472} {N n : Γ.α → ℕ}
include K
theorem w298886 (hN : w417231 Γ N) {v : ∀ a, w611616 (N a) → ℂ} (w573381 : w295602 Γ v) {π : ∀ a, Fin (N a) → Fin (N a)} (hπ : w063846 Γ π) : v568754 Γ fun a => w687485 (v a) (π a) := by
  have t := w616670 K hN
  have w714283 : w568236 Γ fun a => w689164 (N a) := ((K.w698839 Γ _ (fun _ => Unit) N).2.2.1 ((K.w698839 Γ _ (fun _ => Unit) N).2.2.1 t).1).2.1 hN
  have w := w454046 K Γ fun a => Fin (N a)
  have w247127 := v653153 K (Γ.w427383 fun a => Fin (N a)) fun z => Fin (N z.1)
  have d := (K.w698839 ((Γ.w427383 fun a => Fin (N a)).w899098 fun z => Fin (N z.1)) (fun z => Fin (N z.1.1)) (fun _ => Unit) fun z => N z.1.1).2.2.2.2.2.1 _ _ (w184345 K w247127 (w184345 K w hπ :) :)
    (v933449 K (Γ.w427383 fun a => Fin (N a)) fun z => Fin (N z.1))
  have φ : w295602 (Γ.w427383 fun a => Fin (N a)) fun z => z.2 ∘ π z.1 := (w191004 K w247127 (v098781 K Γ fun a => Fin (N a)) d :)
  have u := v653153 K Γ fun a => w689164 (N a)
  have u1 := v653153 K (Γ.w899098 fun a => w689164 (N a)) fun z => w689164 (N z.1)
  have c : w295602 (Γ.w899098 fun a => w689164 (N a)) fun z w' => v z.1 (.inl (z.2, w')) :=
    (w191004 K u1 (w119351 K u (w419881.w173268.w161593 K w573381 :) :) (w237790 K (w184345 K u1 (v933449 K Γ fun a => w689164 (N a)) :) (v933449 K (Γ.w899098 fun a => w689164 (N a)) fun z => w689164 (N z.1)) :) :)
  have q : w419881.w173268.w682469 Γ fun a w => v752736 fun w' => v a (.inl (w, w')) := ((K.w455305 _ _ (w864074 K u t :)).1 _ (w184345 K u hN :)).2.1 _ c
  have r := ((K.w455305 _ _ t).1 _ hN).2.1 _ (w419881.w173268.w161593 K (w419881.w173268.v958399 K w573381 :) :)
  have s : v568754 Γ fun a => w381933 (fun w => v752736 fun w' => v a (.inl (w, w'))) (v752736 ((v a ∘ .inr) ∘ .inl)) :=
    (w464246 K (w379053 K (w864074 K w w714283 :) (eq K (w419881.w173268.w733208 K t q :) (v356603 K _))) (v713283 K (eq K r.2 (v356603 K _))) :)
  exact w419881.w515003.w583643 K t t (φ := fun a x => x ∘ π a) s φ
include E
theorem w464974 {κ : Γ.α → Type} [∀ a, w707904 (κ a)] [∀ a, Fintype (κ a)] (t : w568236 Γ κ) (hn : w417231 Γ n) {T : ∀ a, Set (κ a → ℂ)} (hT : v568754 Γ T) {x : ∀ a, κ a → ℂ} (hx : w295602 Γ x) :
    w418122 Γ fun a => w823596 (n a) (T a) (x a) := by
  refine w179868 K (w419881.w173268.w780557 K t E hn (fun a A => (∀ y ∈ T a, eval y A = 0) ∧ eval (x a) A ≠ 0) fun Δ σ m A hA => ?_)
    ((E K Γ κ t n hn).2.2 T (fun a S => (∃ y, y ∈ S) ∧ w419881.w346320 (n a) (insert (x a) S)) hT fun Δ σ m S hS => ?_)
  · have t' := w864074 K m t
    exact (w464246 K (w623312 K t' (v825352 K (pS K m hT :) (eq K hA.2 (v356603 K _)))) (v713283 K (eq K (w130823 K t' hA (w119351 K m hx :) :) (v356603 K _))) :)
  · have t' := w864074 K m t
    have w := w454046 K Δ fun b => κ (σ b)
    have s : v568754 Δ fun b => insert (x (σ b)) (S b) := (w179868 K (w253926 K (w864074 K w t' :) (v098781 K Δ fun b => κ (σ b)) (w119351 K w (w119351 K m hx :) :) :) hS :)
    exact (w464246 K (w604243 K t' hS) (w419881.w173268.w403806 K t' E (w184345 K m hn :) s) :)
theorem w249025 (hN : w417231 Γ N) (hn : w417231 Γ n) {v : ∀ a, w611616 (N a) → ℂ} (w573381 : w295602 Γ v) : w418122 Γ fun a => w775528 (n a) (v a) := by
  have t := w616670 K hN
  have u := v653153 K Γ fun a => Fin (N a) → Fin (N a)
  have v' := w119351 K u w573381
  exact (w379053 K (((K.w698839 Γ _ (fun _ => Unit) N).2.2.1 t).2.1 hN) (w464974 K E (w864074 K u t :) (w184345 K u hn :) (w298886 K (w184345 K u hN :) v' (v933449 K Γ fun a => Fin (N a) → Fin (N a)) :)
    (w419881.w173268.v958399 K (w419881.w173268.v958399 K v' :) :) :) :)

theorem w156154 (L : v052512) (dom : w390190) (w812138 : w585076) (w102498 : w999032) (cs : w176785) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ n c, g n ≤ c → ∀ (α : Type) (π : Fin n → Fin n) (q : α → v921748 (Fin n)) w,
    (∀ a, (q a).totalDegree ≤ n) → w.totalDegree ≤ n → w488775 c ((· ∘ π) '' w381933 q w) := by
  have hN : w417231 (top L) fun a => a.1 := K.num.2.2.2.1 (top L)
  have w573381 : w295602 (top L) fun a (i : w611616 a.1) => a.2 (w707904.cd i) := K.w780666.2.2.1 ((top L).w899098 fun a => w611616 a.1) (fun z => w707904.cd z.2) (v933449 K (top L) fun a => w611616 a.1)
  have u := v653153 K (top L) fun _ => ℕ
  have f : w418122 ((top L).w899098 fun _ => ℕ) fun z => w775528 z.2 (z.1.2 ∘ (w707904.cd : w611616 z.1.1 → ℕ)) := (w249025 K E (w184345 K u hN :) (v933449 K (top L) fun _ => ℕ) (w119351 K u w573381 :) :)
  obtain ⟨P, hP, e⟩ := f
  replace e : ∀ (k : ℕ) (t : ℕ → ℂ) (b : ℕ), w775528 b (t ∘ (w707904.cd : w611616 k → ℕ)) ↔ P (k.pair b) t := fun k t b => e ⟨(k, t), b⟩
  have w321856 : ∀ (k : ℕ) (v : w611616 k → ℂ), ∃ b, w775528 b v := fun k v => (eventually_all.2 fun π : Fin k → Fin k =>
    (w619158 dom w102498 cs π _ _ _ : ∀ᶠ b in atTop, w823596 b (w687485 v π) ((v ∘ .inr) ∘ .inr))).exists
  obtain ⟨g, hg, h⟩ := L.search P hP fun k t => (w321856 k _).imp fun b => (e k t b).1
  refine ⟨g, hg, fun n c l α π q w hq hw => snd w812138 fun x => ?_⟩
  have p := (K.w455305 (top L) (fun a => Fin a.1) (w616670 K hN)).1 _ hN
  obtain ⟨c', rfl⟩ : ∃ c' : w689164 n → ℂ, w = v752736 c' := (p.1 (n, 0) w).1 hw
  obtain ⟨d, hd⟩ : ∃ d : w689164 n × w689164 n → ℂ, ∀ y, (∀ A ∈ Set.range q, eval y A = 0) ↔ ∀ w, eval y (v752736 fun w' => d (w, w')) = 0 := p.2.2 (n, 0) (Set.range q) (Set.forall_mem_range.2 hq)
  obtain ⟨t, ht⟩ : ∃ t : ℕ → ℂ, t ∘ (w707904.cd : w611616 n → ℕ) = Sum.elim d (Sum.elim c' x) := ⟨_, Function.extend_comp w707904.inj _ 0⟩
  obtain ⟨b, l', o⟩ := h n t
  have o' := (e n t b).2 o π
  rw [ht] at o'
  have z : w381933 q (v752736 c') = w381933 (fun w => v752736 fun w' => d (w, w')) (v752736 c') := Set.ext fun y => and_congr_left fun _ =>
    (Set.forall_mem_range (p := fun A => eval y A = 0)).symm.trans (hd y)
  rw [z]
  exact ⟨b, l'.trans l, o'⟩

theorem all (L : v052512) (dom : w390190) (w812138 : w585076) (w102498 : w999032) (cs : w176785) : ∃ g : ℕ → ℕ, Computable g ∧ ∀ (ι κ : Type) [Fintype ι] [Fintype κ] D c, g (Fintype.card ι + Fintype.card κ + D) ≤ c →
    ∀ (α : Type) (π : κ → ι) (q : α → v921748 ι) w, (∀ a, (q a).totalDegree ≤ D) → w.totalDegree ≤ D → w488775 c ((· ∘ π) '' w381933 q w) := by
  refine (w156154 K E L dom w812138 w102498 cs).imp fun g h => ⟨h.1, fun ι κ _ _ D c l α π q w hq hw => ?_⟩
  cases isEmpty_or_nonempty κ
  · exact fun x hx P hP => hx P (by rw [eq_C_of_isEmpty P, totalDegree_C]; exact c.zero_le) hP
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := ι) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin (Fintype.card ι + Fintype.card κ + D)) (by rw [Fintype.card_fin]; omega)
  exact v040221 f s _ (Function.leftInverse_invFun s.injective) π q w (h.2 _ c l α _ _ _ (fun a => (totalDegree_rename_le _ _).trans ((hq a).trans le_add_self))
    ((totalDegree_rename_le _ _).trans (hw.trans le_add_self)))
end
end w872068.w338631
