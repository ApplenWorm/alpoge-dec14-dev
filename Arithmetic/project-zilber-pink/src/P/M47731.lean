import P.M34877
import P.M31695

set_option autoImplicit false
namespace w837530.w678882
open w581521 w175273 w175273.w892357 Filter
variable {n : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {Γ : Subgroup (w473129 n)}

theorem w139861 (x : w295602 n ℚ) : ∀ᶠ s in atTop, w384056 s x := eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
theorem w446095 (D : w194980 n) : ∀ᶠ s in atTop, v721114 D s := by
  obtain ⟨T, e⟩ := IsNoetherian.noetherian D.u
  exact (eventually_ge_atTop n).and ((eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _).and ((w139861 _).and ((T.eventually_all.2 fun x _ => w139861 x).mono fun s h =>
      e.ge.trans (Submodule.span_mono fun x m => ⟨e.le (Submodule.subset_span m), h x m⟩))))
theorem w883163 (h : w175273.v724242 D μ₀ Γ) : ∀ᶠ s in atTop, v185394 D μ₀ Γ s :=
  let ⟨_, f, t⟩ := h.2
  (eventually_ge_atTop _).mono fun _ l => ⟨h.1, f.toFinset, l, fun γ m => (t γ m).imp fun _ i => ⟨f.mem_toFinset.2 i.1, i.2⟩⟩
theorem w812760 {δ δ' : ℕ} {V} (h : v468098 D μ₀ Γ δ V) (l : δ ≤ δ') : v468098 D μ₀ Γ δ' V := h.imp fun _ h => ⟨fun _ m =>
  let ⟨k, a, s, f, b, c⟩ := h.1 m
  ⟨k, a.trans l, s, f, fun χ i => ⟨fun j => ((b χ i).1 j).imp l.trans' l.trans', (b χ i).2⟩, c⟩, h.2⟩
theorem w595057 : w868745 := fun _ em w779923 lm pa mp w537118 w899098 w685942 S al n D μ₀ Γ h₀ ar => by
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := em n D μ₀ h₀
  obtain ⟨M₀, m0, z⟩ := w228282.w143928.v873474 (w779923 n D μ₀ h₀ g r B 𝔲 e) (lm g)
  have m := Nat.mul_pos three_pos m0
  obtain ⟨⟨Λ, gp⟩, h⟩ := z (3 * M₀) m (dvd_mul_left _ _)
  replace h := h (dvd_mul_right _ _) r B _ _ _ ((S.C B.D).base _ m (dvd_mul_right _ _)).1
  obtain ⟨c, c1, d⟩ := w685942 n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨c', c2, f⟩ := al g r _ B h
  obtain ⟨s1, s2, w624511⟩ := mp n D μ₀ h₀ g r B 𝔲 e _ _ _ Λ h gp
  obtain ⟨𝒯, w097175⟩ := h.mod
  obtain ⟨d1, d2⟩ := w624511 (fun x => c x + x) fun δ => ⟨fun V v => ((d δ).1 V v).imp fun _ i => ⟨fun P j =>
    ⟨(i.1 P j).1.imp fun _ k => ⟨k.1.trans le_self_add, k.2⟩, (i.1 P j).2⟩, i.2⟩, fun Z v => w812760 ((d δ).2 Z v) le_self_add⟩
  have w915672 : Monotone fun x => c x + x := c1.add monotone_id
  obtain ⟨R, r1, r2, w080042, w773159⟩ := ((eventually_ge_atTop 65536).and ((w446095 D).and ((w883163 gp.1).and (w883163 ar)))).exists
  exact ⟨_, w899098 n D μ₀ h₀ Λ Γ R _ r1 r2 w080042 w773159 (fun x z l => w915672 ((ack_mono_right 6).iterate 1 (Nat.add_le_add_right (c2 (w915672 l)) _)))
    (w537118 n D μ₀ h₀ Λ _ gp.1 (pa n D μ₀ h₀ Λ _ _ _ _ 𝒯 _ _ (_ + 65536) _ c' gp.1 w097175 s1 s2 le_add_self le_self_add w915672
      (fun _ => le_add_self) d1 d2 f))⟩
end w837530.w678882
