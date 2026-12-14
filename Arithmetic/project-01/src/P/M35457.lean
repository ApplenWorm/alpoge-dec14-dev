import P.M09621

set_option autoImplicit false
noncomputable section
namespace w419881.w701012
open w419881.w688233 w419881.w688233.w707904 Primrec
theorem w563865 (t u : ℕ → ℂ) (n : ℕ) : w392675 t u (2 * n) = t n := by rw [w392675, if_pos (by omega), Nat.mul_div_cancel_left n two_pos]
theorem w710750 (t u : ℕ → ℂ) (n : ℕ) : w392675 t u (2 * n + 1) = u n := by rw [w392675, if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
theorem w263080 : Primrec fun n : ℕ => 2 * n := nat_mul.comp (const 2) .id
theorem v294300 (L : v052512) {p q : ℕ → ℕ} (hp : Primrec p) (hq : Primrec q) : L.G fun k t => t (p k) = t (q k) := by
  have := L.all _ (fun _ => 0) (L.w876644 _ id (fun k n => if n = 0 then 2 * p k else if n = 1 then 2 * q k else 2 * 0 + 1) L.add .id
    (Primrec.ite (Primrec.eq.comp snd (const 0)) (w263080.comp (hp.comp fst)) (Primrec.ite (Primrec.eq.comp snd (const 1)) (w263080.comp (hq.comp fst)) (const _))).to₂) (const 0)
  refine (show _ = _ from funext₂ fun k t => propext ?_).subst (motive := L.G) this
  show (∀ u : ℕ → ℂ, _ → w392675 t u (2 * p k) = w392675 t u (2 * q k) + w392675 t u (2 * 0 + 1)) ↔ _
  simp only [w563865, w710750]
  exact ⟨fun h => (h 0 fun _ _ => rfl).trans (add_zero _), fun h u z => by rw [z 0 le_rfl, add_zero, h]⟩
section
variable {Γ Δ : w632472} {σ : Δ.α → Γ.α} (h : v838904 Γ Δ σ) (ι : Γ.α → Type) [∀ a, w707904 (ι a)]
include h
theorem w313020 : v838904 (Γ.w427383 ι) (Δ.w427383 fun b => ι (σ b)) fun z => ⟨σ z.1, z.2⟩ := by
  obtain ⟨e, ⟨g, w605533, hg⟩, v, w165243, w573381⟩ := h
  refine ⟨e, ⟨g, w605533, fun z => hg z.1⟩, fun k n => if n % 2 = 0 then 2 * v k (n / 2) else n, (Primrec.ite (Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 0))
    (w263080.comp (w165243.comp fst (nat_div.comp snd (const 2)))) snd).to₂, fun z => funext fun n => ?_⟩
  show w392675 (Γ.arr (σ z.1)) _ n = w392675 (Δ.arr z.1) _ (if n % 2 = 0 then 2 * v (Δ.enc z.1) (n / 2) else n)
  by_cases c : n % 2 = 0
  · rw [if_pos c, w563865, w392675, if_pos c, w573381]
    rfl
  · rw [if_neg c, w392675, w392675, if_neg c, if_neg c]
theorem w552787 {P : Γ.α → Prop} (p : w418122 Γ P) : w418122 Δ fun b => P (σ b) := by
  obtain ⟨e, ⟨g, w605533, hg⟩, v, w165243, w573381⟩ := h
  obtain ⟨P', a, b⟩ := p
  exact ⟨_, Δ.L.w876644 P' g v (e.symm.subst (motive := fun L : v052512 => L.G P') a) w605533 w165243, fun x => (b _).trans (congrArg₂ P' (hg x) (w573381 x)).to_iff⟩
theorem w915075 {F : Γ.α → ℂ} (p : w193074 Γ F) : w193074 Δ fun b => F (σ b) := w552787 (w313020 h fun _ => Unit) p
theorem w483063 {v : ∀ a, ι a} (p : w063846 Γ v) : w063846 Δ fun b => v (σ b) :=
  let ⟨_, ⟨g, w605533, hg⟩, _⟩ := h
  let ⟨f, pf, hf⟩ := p
  ⟨fun n => f (g n), pf.comp w605533, fun b => (hf _).trans (congrArg f (hg b))⟩
end
theorem v207258 : w596725 := by
  intro Γ ι _
  refine ⟨⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨fun n => n.unpair.1, fst.comp unpair, fun z => (congrArg Prod.fst (Nat.unpair_pair _ _)).symm⟩, fun _ n => n, Primrec₂.right, fun _ => rfl⟩,
    ⟨rfl, ⟨id, .id, fun _ => rfl⟩, fun _ n => 2 * n, (w263080.comp snd).to₂, fun z => funext fun n => (w563865 _ _ n).symm⟩,
    ⟨fun n => n.unpair.2, snd.comp unpair, fun z => (congrArg Prod.snd (Nat.unpair_pair _ _)).symm⟩,
    ⟨_, v294300 Γ.L (p := fun _ => 2 * 0 + 1) (q := fun k => 2 * (2 * k.unpair.2 + 1)) (const _) (w263080.comp (succ.comp (w263080.comp (snd.comp unpair)))), fun z => ?_⟩,
    fun Δ σ h => ⟨fun Θ τ h' => ⟨h'.1.trans h.1, w483063 h' _ h.2.1, ?_⟩, fun v p => ⟨h.1, ?_, h.2.2⟩, w313020 h ι, fun P => w552787 h, fun F => w915075 h, ?_, ?_,
      fun v => w483063 h ι, fun P ⟨⟨N, a, b⟩, c⟩ => ⟨⟨_, w483063 h _ a, fun x => b _⟩, w915075 (w313020 h ι) c⟩⟩⟩
  · simp only [w563865, w710750, Nat.unpair_pair]
    exact Eq.congr (inj.extend_apply z.2 0 ()).symm (inj.extend_apply z.1.1.2 0 z.1.2).symm
  · obtain ⟨v, w165243, w573381⟩ := h.2.2
    obtain ⟨-, ⟨g, w605533, hg⟩, w, w857491, hw⟩ := h'
    exact ⟨fun k n => w k (v (g k) n), (w857491.comp fst (w165243.comp (w605533.comp fst) snd)).to₂, fun b => (w573381 _).trans (congrArg₂ (fun s k => s ∘ v k) (hw b) (hg b))⟩
  · obtain ⟨g, w605533, hg⟩ := h.2.1
    obtain ⟨f, pf, hf⟩ := p
    exact ⟨fun n => (g n).pair (f n), Primrec₂.natPair.comp w605533 pf, fun b => congrArg₂ Nat.pair (hg b) (hf b)⟩
  · obtain ⟨g, w605533, hg⟩ := h.2.1
    exact fun p ⟨q, a, b⟩ => ⟨fun n => q (g n), a.comp w605533, fun x => (b _).trans (congrArg q (hg x)).to_iff⟩
  · obtain ⟨g, w605533, hg⟩ := h.2.1
    exact fun ⟨b, m, pb, pm, e⟩ => ⟨fun n => b (g n), fun k n => m (g k) n, pb.comp w605533, pm.comp₂ (w605533.comp fst).to₂ Primrec₂.right, fun x =>
      (hg x).subst (motive := fun k => (∀ i : ι (σ x), cd i < b k) ∧ ∀ n, m k n ↔ ∃ i : ι (σ x), cd i = n) (e _)⟩
end w419881.w701012
