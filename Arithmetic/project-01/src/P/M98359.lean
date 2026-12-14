import P.M09621

set_option autoImplicit false
namespace w419881.w068613
open w419881.w688233 w419881.w688233.w707904 Function

theorem w617231 (L : v052512) {P Q : ℕ → (ℕ → ℂ) → Prop} (p : L.G P) (q : L.G Q) : L.G fun k t => P k t → Q k t := by
  simpa only [not_and, not_not] using L.not _ (L.and _ _ p (L.not _ q))
theorem w834850 (L : v052512) {v : ℕ → ℕ} (h : Primrec v) : L.G fun k t => t (v k) = 0 := by
  simpa only [comp_apply, left_eq_add] using L.w876644 _ id (fun k _ => v k) L.add Primrec.id (h.comp Primrec.fst)
theorem w681953 (L : v052512) {m : ℕ → ℕ → Prop} (h : PrimrecRel m) : L.G fun k _ => m k.unpair.1 k.unpair.2 :=
  L.nat _ (h.comp (Primrec.fst.comp Primrec.unpair) (Primrec.snd.comp Primrec.unpair))
theorem v280951 {v : ℕ → ℕ} (h : Primrec v) : Primrec fun k => 2 * v k + 1 := Primrec.nat_double_succ.comp h
theorem w329752 (t u : ℕ → ℂ) (n : ℕ) : w392675 t u (2 * n + 1) = u n := by
  rw [w392675, ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

variable {Γ : w632472} {ι : Γ.α → Type} [∀ a, w707904 (ι a)]
theorem w804249 {P Q : Γ.α → Prop} (p : w418122 Γ P) (q : w418122 Γ Q) : w418122 Γ fun a => P a → Q a :=
  p.elim fun _ p => q.elim fun _ q => ⟨_, w617231 _ p.1 q.1, fun a => imp_congr (p.2 a) (q.2 a)⟩
theorem w138476 (T : w568236 Γ ι) {P : ∀ a, ι a → Prop} (h : w418122 (Γ.w899098 ι) fun z => P z.1 z.2) : w418122 Γ fun a => ∀ i, P a i := by
  obtain ⟨b, m, pb, pm, t⟩ := T
  obtain ⟨P', g, e⟩ := h
  refine ⟨_, Γ.L.w375114 _ b (w617231 _ (w681953 _ pm) g) pb, fun a => ⟨fun h n _ u => ?_, fun h i => (e ⟨a, i⟩).2 (h _ ((t a).1 i) ?_)⟩⟩
  · rw [Nat.unpair_pair] at u
    obtain ⟨i, rfl⟩ := ((t a).2 n).1 u
    exact (e ⟨a, i⟩).1 (h i)
  · rw [Nat.unpair_pair]
    exact ((t a).2 _).2 ⟨i, rfl⟩
theorem w379228 (T : w568236 Γ ι) {P : ∀ a, (ι a → ℂ) → Prop} (h : w418122 (Γ.w427383 ι) fun z => P z.1 z.2) : w418122 Γ fun a => ∀ x, P a x := by
  obtain ⟨b, m, pb, pm, t⟩ := T
  obtain ⟨P', g, e⟩ := h
  refine ⟨_, Γ.L.all _ b (w617231 _ (Γ.L.w375114 _ b (w617231 _ (Γ.L.not _ (w681953 _ pm)) (w834850 _ (v280951 (Primrec.snd.comp Primrec.unpair)))) pb) g) pb, fun a => ?_⟩
  simp only [Nat.unpair_pair, w329752, (t a).2]
  refine ⟨fun h u u1 w780697 => ?_, fun h x => (e ⟨a, x⟩).2 (h _ (fun n l => extend_apply' _ _ _ fun ⟨i, w⟩ => (w ▸ (t a).1 i).not_ge l) fun n _ w => extend_apply' _ _ _ w)⟩
  have : u = extend cd (fun i : ι a => u (cd i)) 0 := funext fun n => by
    by_cases w : ∃ i : ι a, cd i = n
    · obtain ⟨i, rfl⟩ := w
      rw [inj.extend_apply]
    · rw [extend_apply' _ _ _ w]
      exact (lt_or_ge n _).elim (w780697 n · w) (u1 n)
  rw [this]
  exact (e ⟨a, _⟩).1 (h _)
theorem v370822 (T : w568236 Γ ι) {x : ∀ a, ι a → ℂ} (h : w295602 Γ x) : w418122 ((Γ.w427383 ι).w899098 fun z => ι z.1) fun z => z.1.2 z.2 = x z.1.1 z.2 := by
  obtain ⟨b, m, pb, -, t⟩ := T
  obtain ⟨Q, g, e⟩ := h
  refine ⟨_, Γ.L.w876644 Q id (fun k n => if n % 2 = 0 then n else if n = 1 then 2 * k.unpair.2 + 1 else 2 * b k.unpair.1 + 1) g Primrec.id
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)) Primrec.snd
      (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) ((v280951 (Primrec.snd.comp Primrec.unpair)).comp Primrec.fst)
        ((v280951 (pb.comp (Primrec.fst.comp Primrec.unpair))).comp Primrec.fst))), fun ⟨⟨a, y⟩, i⟩ => (e ⟨⟨a, i⟩, fun _ => y i⟩).trans (congrArg (Q _) (funext fun n => ?_)).to_iff⟩
  simp only [comp_apply, Nat.unpair_pair]
  split_ifs with p q
  · simp only [w392675, p, ite_true]
  · rw [q, w329752, inj.extend_apply]
    exact (w329752 _ _ 0).trans (inj.extend_apply _ _ ())
  · rw [w329752, extend_apply' _ _ _ fun ⟨j, w⟩ => ((t a).1 j).ne w, w392675, ite_eq_right p]
    exact extend_apply' _ _ _ fun ⟨_, (w : 0 = n / 2)⟩ => by omega

theorem w710044 : w109268 := ⟨fun Γ _ _ ⟨_, g, e⟩ => ⟨⟨_, Γ.L.not _ g, fun a => (e a).not⟩, fun ⟨_, g', e'⟩ => ⟨_, Γ.L.and _ _ g g', fun a => (e a).and (e' a)⟩⟩,
  fun Γ _ ⟨q, h, e⟩ => ⟨_, Γ.L.nat q h, e⟩, fun Γ ι _ _ T => ⟨fun _ => w138476 T, fun P h => ⟨w379228 T h, fun x v => by
    have T' : w568236 (Γ.w427383 ι) fun z => ι z.1 := T.imp fun _ => Exists.imp fun _ u => ⟨u.1, u.2.1, fun z => u.2.2 z.1⟩
    simpa only [← funext_iff, forall_eq] using w379228 T (P := fun a y => (∀ i, y i = x a i) → P a y)
      (w804249 (w138476 T' (P := fun z i => z.2 i = x z.1 i) (v370822 T v)) h)⟩⟩⟩
end w419881.w068613
