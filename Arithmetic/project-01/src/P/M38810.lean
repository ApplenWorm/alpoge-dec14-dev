import P.M90167
import P.M65882
import P.M50108

noncomputable section
namespace w439130.w078010
open w357961 w357961.w560388.w846893 MvPolynomial w439130.w966260.v542217 w439130.w906888
open w357961.w080701 (w702044)

private theorem w906949 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {α β S : Type}
    [CommRing S] [Algebra K S] (hn : 0 < n) (den : MvPolynomial α (WittVector p K))
    (x : w300491 p (α ⊕ β) S) :
    ev K (fun _ : α ⊕ β => n) x (w445050 p K n (β := β) den) =
      (w092630 p K (x ∘ Sum.inl) den).coeff 0 ^ p ^ (n - 1) := by
  simp only [w445050, map_pow]
  congr 1
  have key : ∀ W : WittVector p (w007973 K n (α ⊕ β)), ev K (fun _ : α ⊕ β => n) x (W.coeff 0) =
      WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom W) :=
    fun W => by simp [WittVector.map_coeff]
  rw [key]
  change WittVector.constantCoeff (WittVector.map (ev K _ x).toRingHom
      (eval₂ (WittVector.map (algebraMap K (w007973 K n (α ⊕ β)))) (fun a => w317477 p _ K (Sum.inl a))
        den)) =
    WittVector.constantCoeff (eval₂ (WittVector.map (algebraMap K S)) (x ∘ Sum.inl) den)
  rw [eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
  congr 1
  · ext w
    simp [WittVector.map_coeff]
  · funext a
    simp only [ev, AlgHom.toRingHom_eq_coe, w317477, Function.comp_apply,
      WittVector.constantCoeff_apply, WittVector.map_coeff, WittVector.coeff_mk, hn, ↓reduceDIte,
      RingHom.coe_coe]
    exact aeval_X _ _

theorem w894406 : w044297 := by
  intro w564485 w953084 w630204 N n k H len t c hn hc k' hk' p _ α β κ _ _ _ den num ρ u τ γ hden
    hnum hρ hτ w487204 x hx w225853
  by_cases h0 : w445050 p (w702044 p) n (β := β) den = 0
  · have h := congrArg (ev (w702044 p) (fun _ : α ⊕ β => n) fun l => x (.inl l)) h0
    rw [w906949 hn, map_zero] at h
    have hw : w092630 p (w702044 p) ((fun l => x (.inl l)) ∘ Sum.inl) den =
        eval (fun l => x (.inl (.inl l))) den := by
      simp only [w092630, coe_eval₂Hom, eval]
      congr 1
    rw [hw] at h
    exact pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.mp h
  obtain ⟨T, w275348, w313712, w795580, w307406⟩ :=
    (w564485 p (w702044 p) n).1 α β den num N 1 hn one_pos hden hnum h0
  let D : w044297.v999155 p α β κ :=
    { n := n, N := N, k := k, H := H, len := len, t := t, c := c, k' := k', den := den,
      num := num, ρ := ρ, u := u, τ := τ, γ := γ, w054410 := hn, w698356 := hc, w724485 := hk',
      w827875 := hden, num_le := hnum, w462804 := hρ, w270539 := hτ, w313984 := h0, T := T,
      w194135 := w275348, T_one := by rw [w313712, mul_one],
      w073507 := fun ω t₀ δ A ht₀ hω hA => by simpa only [mul_one] using w795580 ω t₀ δ A ht₀ hω hA,
      w830762 := fun b A hb hA hV => by simpa [w717044, w783971] using w307406 b A hb hA hV,
      w572395 := (w564485 p (w702044 p) n).2.2.2.1, w953084 := w953084, w630204 := w630204 }
  obtain ⟨𝒞, h𝒞⟩ := D.w452702 w487204
  have w062250 : ∀ a ≤ D.len, D.w576900 𝒞 a := by
    intro a
    induction a with
    | zero => exact fun _ => D.w115460 𝒞 h𝒞
    | succ a ih => exact fun ha => D.w729975 𝒞 h𝒞 ha (ih (Nat.le_of_succ_le ha))
  exact D.w598938 𝒞 h𝒞 (w062250 _ le_rfl) x hx w225853

end w439130.w078010
