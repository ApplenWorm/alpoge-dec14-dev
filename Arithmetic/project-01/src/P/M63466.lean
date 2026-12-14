import P.M09621

set_option autoImplicit false
namespace w419881.w321279
open w419881.w688233 w419881.w688233.w707904

theorem v844016 {b : ℕ → ℕ} {h : ℕ → ℕ → ℕ} (hb : Primrec b) (hh : Primrec₂ h) : Primrec fun k => ∑ n ∈ Finset.range (b k), h k n :=
  (Primrec.nat_rec' hb (Primrec.const 0) (h := fun k p => p.2 + h k p.1)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (hh.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))).of_eq fun k => by
    induction b k with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ← ih]

theorem w290563 (z : ℤ) : cd z = Sum.elim (2 * ·) (2 * · + 1) (Equiv.intEquivNatSumNat z) := by
  rw [← Equiv.natSumNatEquivNat_apply]
  rfl

theorem v777704 {Γ : w632472} {p : Γ.α → Prop} (h : w682678 Γ p) [DecidablePred p] : w417231 Γ fun a => if p a then 1 else 0 := by
  classical
  obtain ⟨q, hq, e⟩ := h
  exact ⟨fun k => if q k then 1 else 0, Primrec.ite hq (Primrec.const 1) (Primrec.const 0), fun a => if_congr (e a) rfl rfl⟩

theorem v480196 {Γ : w632472} {p : Γ.α → Prop} (h : w682678 Γ p) : w682678 Γ fun a => ¬ p a :=
  let ⟨_, hq, e⟩ := h
  ⟨_, hq.not, fun a => not_congr (e a)⟩

theorem v078602 {Γ : w632472} {ι : Γ.α → Type} [∀ a, w707904 (ι a)] [∀ a, Fintype (ι a)] (t : w568236 Γ ι) (g : ∀ a, ι a → ℕ) (h : w417231 (Γ.w899098 ι) fun z => g z.1 z.2) :
    w417231 Γ fun a => ∑ i, g a i := by
  classical
  obtain ⟨b, m, hb, hm, e⟩ := t
  obtain ⟨G, hG, f⟩ := h
  refine ⟨fun k => ∑ n ∈ Finset.range (b k), if m k n then G (k.pair n) else 0,
    v844016 hb (Primrec.ite hm (hG.comp Primrec₂.natPair) (Primrec.const 0)), fun a => ?_⟩
  show ∑ i, g a i = ∑ n ∈ Finset.range (b (Γ.enc a)), if m (Γ.enc a) n then G ((Γ.enc a).pair n) else 0
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => cd i) (fun i _ => Finset.mem_filter.2 ⟨Finset.mem_range.2 ((e a).1 i), ((e a).2 _).2 ⟨i, rfl⟩⟩)
    (fun _ _ _ _ h => inj h) (fun n q => ?_) fun i _ => f ⟨a, i⟩
  obtain ⟨i, r⟩ := ((e a).2 n).1 (Finset.mem_filter.1 q).2
  exact ⟨i, Finset.mem_univ i, r⟩

theorem v952775 : w181703 := by
  refine ⟨fun Γ u v ⟨f, hf, a⟩ ⟨g, hg, b⟩ => ?_, fun Γ z ⟨f, hf, a⟩ => ?_, fun Γ p q h => ⟨v480196 h, fun ⟨g, hg, b⟩ => ?_, v777704 h⟩,
    fun Γ => ⟨id, Primrec.id, fun _ => rfl⟩, fun Γ ι _ _ t => ⟨v078602 t, fun p h => ?_⟩⟩
  · have a : ∀ x, u x = f (Γ.enc x) := a
    have b : ∀ x, v x = g (Γ.enc x) := b
    have k : ∀ h : ℕ → ℕ → ℕ, Primrec₂ h → w417231 Γ fun x => h (u x) (v x) := fun h hh => ⟨_, hh.comp hf hg, fun x => congrArg₂ h (a x) (b x)⟩
    exact ⟨k, k _ (Primrec₂.unpaired'.1 Nat.Primrec.pow), ⟨_, Primrec.nat_mul.comp (Primrec.const 2) hf, fun x => (w290563 _).trans (congrArg (2 * ·) (a x))⟩,
      fun p hp => ⟨_, hp.comp hf hg, fun x => .of_eq (congrArg₂ p (a x) (b x))⟩⟩
  · refine ⟨fun k => (f k + 1) / 2, Primrec.nat_div.comp (Primrec.succ.comp hf) (Primrec.const 2), fun x => ?_⟩
    show (z x).natAbs = (f (Γ.enc x) + 1) / 2
    rw [← a, w290563]
    generalize z x = y
    rcases y with n | n
    · show n = (2 * n + 1) / 2
      omega
    · show n + 1 = (2 * n + 1 + 1) / 2
      omega
  · obtain ⟨f, hf, a⟩ := h
    exact ⟨_, hf.and hg, fun x => and_congr (a x) (b x)⟩
  · classical
    obtain ⟨g, hg, e⟩ := v078602 t (fun a i => if ¬ p a i then 1 else 0) (v777704 (v480196 h))
    refine ⟨fun k => g k = 0, Primrec.eq.comp hg (Primrec.const 0), fun a => ?_⟩
    have e : ∑ i, (if ¬ p a i then 1 else 0) = g (Γ.enc a) := e a
    show (∀ i, p a i) ↔ g (Γ.enc a) = 0
    rw [← e, Finset.sum_eq_zero_iff]
    simp

end w419881.w321279
