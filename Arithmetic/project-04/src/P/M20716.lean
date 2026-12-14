import P.M00897
import P.M85792
import P.M82708
import P.M37679

set_option autoImplicit false
noncomputable section
namespace w258468.w496427.V
open w955610 Submodule Set Filter w803620 w803620.w707098
open Fintype (card)
open w258468.V (v688623 w413139)
open w740347.w196953 (w033648 w727035 w398963 w878349 w199037 w023119)
open w740347.w821864 (w682062 w696482 v035323 w537204 w595857)
open w740347.w821864.w961996 (w538126)
open w740347.w821864.w314287 (w138166)
open w848704 (w687479)
def w138478 {Ω R τ κ : Type} [Field Ω] [Field R] [Algebra w687479 Ω] [Algebra Ω R] [Algebra w687479 R] [Fintype τ] [Fintype κ] [DecidableEq τ] [DecidableEq κ]
    (W : w696482 w687479) (t : τ → Ω) (y : κ → R) (z : Option κ → R) (s a N n : ℕ) (V : Submodule Ω R) (K : ℕ → Submodule Ω R) (F₀ : ℕ → Set R) (p : ℕ) (G : Set R) : Prop :=
  ∃ (_ : w878349 (W Ω p) (W R p)) (C : _) (j : ℕ) (i : Fin (n + 1)) (F : Submodule (w740347.w196953.w452652 (W Ω p)) (w740347.w196953.w452652 (W R p))), w033648 p (w398963 (W R p) ∘ Sum.elim (algebraMap Ω R ∘ t) y) C ∧
    p = s * j + (s * (N + i) + 1) ∧ F ≤ w199037 (W Ω p) (W R p) V ∧ w803620.w446596 p (w398963 _ ∘ y) C (span _ (w398963 (W R p) '' F₀ p) ^ (a * j) * w199037 _ _ (K i)) F ∧
      (∃ h ≠ 0, ∀ x ∈ insert 1 (range (w398963 (W R p) ∘ z)), h * x ∈ F) ∧ G = w803620.v379560 W V p F
theorem w152994 (w154311 : w258468.V.w862192) (w481204 : w258468.V.w775030) (w676138 : w803620.w846000) (w072722 : w803620.w243048) (pow : w803620.w896348) (w499190 : w803620.w681056) (w761743 : w803620.w942037) (cert : w803620.w870198) (init : w803620.w230445) (w715666 : w803620.w743359)
    (lim : w803620.w719631) : w258468.V.w264206 := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D w442252 tb w971534 w281695 gt W hW z l w702372 g w586492 w317680 hg
  have := w684624 w687479 Ω
  have w971688 := v021549.trans w442252 w971534.fg
  have := w510753 w442252
  have := w510753 w971688
  obtain ⟨D₀, f₀, -⟩ := (w676138 w687479 Ω w442252 τ t tb).1
  obtain ⟨D₁, f₁, -⟩ := (w676138 w687479 R w971688 _ _ (w398686 tb w971534.tb)).1
  obtain ⟨D₃, f₃, -⟩ := (w676138 w687479 R w971688 _ _ w317680).1
  have rel := (w072722 w687479 Ω R (τ ⊕ κ) κ _ D₁ D Function.Embedding.inr f₁ w971534 (Sum.forall.2 ⟨fun i _ => ⟨t i, rfl⟩, fun i h => absurd ⟨i, rfl⟩ h⟩)).2
  have w022064 : range (v688623 t) = range t := (Fintype.equivFin τ).symm.surjective.range_comp t
  have al : Algebra.IsAlgebraic (IntermediateField.adjoin w687479 (range (v688623 t))) Ω := w022064 ▸ tb.isAlgebraic_field
  obtain ⟨e, h⟩ := w154311 Ω R w971534.fg κ y D w971534 (Option κ) z l w702372 g w586492 gt hg
  obtain ⟨M, x, θ, N₀, w457948, w594299⟩ := h (e + 1)
  have w513829 := w738688 (card κ) e l
  generalize (card κ + 2) ^ 2 * (l + 1) = a at w513829 ⊢
  generalize e + l * (e + 1) = e' at w513829 w457948
  obtain ⟨s, hs, F₀, ⟨w983202, w648733⟩, hF⟩ : ∃ s, s = e' * (card κ + 2) + 1 ∧ ∃ F, w413139 W t y D s s F ∧ ∀ p, ∀ g ∈ span Ω {θ ^ (card κ + 2)} * v657442 Ω x, g ∈ W R p → g ∈ F p :=
    ⟨_, rfl, w481204 Ω R τ κ t y D w442252 tb w971534 w281695 gt W hW M x θ e' N₀ w457948⟩
  rw [← hs] at w513829
  have s1 : 1 < s := hs ▸ Nat.succ_lt_succ (Nat.mul_pos w457948.pos (Nat.succ_pos _))
  have s0 := zero_lt_one.trans s1
  have a0 : 0 < a := Nat.pos_of_mul_pos_left ((Nat.mul_pos (Nat.succ_pos _) s0).trans_le w513829)
  have fU := (w761743 Ω R w971534.fg κ y D w971534 s).1
  have w249025 := (w761743 Ω R w971534.fg κ y D w971534 (a + 1)).1
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank Ω (w392597 D (a + 1)) < n := ⟨_, Nat.lt_add_one _⟩
  obtain ⟨l', K, ch, hK⟩ := w102136 w971534 w457948 (fun a => (D₁ (.inl a)).restrictScalars ℤ) (fun a c => ⟨_, ((f₀.v929462 f₁ c).1 a).symm⟩) (fU.pow a) (Nat.mul_pos s0 a0) n (a + 1)
  have wt : ∀ i, e' * (s * a * l') + (i * (s * a) + (a + 1)) = (s * (e' * l' + i) + 1) * a + 1 := fun i => by ring
  have w413455 : ∀ i : Fin (n + 1), (K i).FG := fun i => (w267339 _ x θ _ _).of_le (hK i i.is_le).2.2
  have cl : ∀ i : Fin (n + 1), w056596 W t y s (s * (e' * l' + i)) a (w392597 D s) (K i) (w392597 D (a + 1)) := fun i => w884758 lim hW f₀ f₁ rel s0 fU (w413455 i) le_rfl fun g q => by
    rw [← wt]
    exact w566685.2 ((cert Ω R w971534.fg κ y D w971534 M x θ e' N₀ w457948).2 _ _ (hK i i.is_le).2.1 g ((hK i i.is_le).2.2 q))
  choose w988597 w892533 w498638 w763547 w821985 _ hK' using fun i : Fin (n + 1) => init w687479 Ω R τ κ t y D w442252 tb w971534 w281695 gt M x θ e' N₀ w457948 _ _ (hK i i.is_le).2.1 _ (hK i i.is_le).2.2
  have ev := v817048 hW f₀ f₁ f₃ fU w249025 hn (fun i l => (hK i l).1) ch (pow_ne_zero (card κ + 2) w457948.ne) s0 w513829 cl
  generalize e' * l' = N at wt cl ev
  have key : ∀ p, ∃ G : Set R, (∀ g ∈ G, g ∈ w392597 D (a + 1) ∧ g ∈ W R p) ∧ ((∃ G, w138478 W t y z s a N n (w392597 D (a + 1)) K F₀ p G) → w138478 W t y z s a N n (w392597 D (a + 1)) K F₀ p G) := fun p => by
    by_cases q : ∃ G, w138478 W t y z s a N n (w392597 D (a + 1)) K F₀ p G
    · obtain ⟨G, q⟩ := q
      refine ⟨G, ?_, fun _ => q⟩
      obtain ⟨_, C, j, i, F, -, -, -, -, -, rfl⟩ := q
      exact fun g a => ⟨a.1, a.2.1⟩
    · exact ⟨∅, fun g a => a.elim, fun a => (q a).elim⟩
  choose G hG tg using key
  have ex : ∀ᶠ p in w727035, p % s = 1 → w138478 W t y z s a N n (w392597 D (a + 1)) K F₀ p (G p) := by
    unfold w213904 at ev
    filter_upwards [ev, (w537204 W hW Ω R).1, (w537204 W hW w687479 R).1, (w595857 W hW R R).2 _ _ D₁ (v099498 f₁), w138166] with p u ⟨⟨_⟩, _⟩ ⟨⟨_⟩, _, _⟩ c pp q
    obtain ⟨E, f, -⟩ := c
    obtain ⟨C, hC⟩ := w023119 p (w740347.w196953.w452652 (W w687479 p)) _ _ _ E pp f
    have e1 : p = s * (p / s) + 1 := q ▸ (Nat.div_add_mod p s).symm
    obtain ⟨i, j, u0, F, u1, w780697, w991243⟩ := u C _ hC e1 (span _ (w398963 (W R p) '' F₀ p)) (span_mono (image_mono fun g m => (w983202 p g m).1)) fun b m => by
      obtain ⟨g, g1, g2, rfl⟩ := w538126.1 m
      exact subset_span ⟨g, hF p g (((mul_comm _ _).trans_le (mul_le_mul' le_rfl w594299)) g1) g2, rfl⟩
    exact tg p ⟨_, _, C, j, i, F, hC, u0, u1, w780697, w991243, rfl⟩
  refine ⟨s, s1, G, ⟨hG, fun I _ _ L _ _ _ _ ι w857491 => ?_⟩, ex.mono fun p q pm => ?_⟩
  swap
  · obtain ⟨_, C, j, i, F, -, -, l, -, ⟨u, u0, hu⟩, e⟩ := q pm
    have w384715 : ∀ x ∈ F, ∃ g ∈ G p, w398963 (W R p) g = x := fun x hx => by
      obtain ⟨g, g1, g2, rfl⟩ := w538126.1 (l hx)
      exact ⟨g, e.ge ⟨g1, g2, hx⟩, rfl⟩
    obtain ⟨g, g1, g2⟩ := w384715 _ (hu 1 (.inl rfl))
    rw [mul_one] at g2
    subst g2
    exact ⟨g, g1, u0, fun i => w384715 _ (hu _ (.inr ⟨i, rfl⟩))⟩
  obtain ⟨fL, -, -, w768640, -⟩ := pow.2 Ω R w971534.fg w281695 L I ι w857491
  replace fL := v021549.trans w442252 fL
  have := w510753 fL
  obtain ⟨⟨D₂, f₂, un⟩, -⟩ := w676138 w687479 L fL _ (Z t y ι) (w398686 tb (w768640 κ y w971534.tb))
  obtain ⟨M₀, w524152, hM, w669737⟩ := w648733 I L ι w857491
  have : ∀ i : Fin (n + 1), ∃ (U : Submodule w687479 L) (c : ℕ), U.FG ∧ span Ω (U : Set L) = pm ι (K i) ∧ ∀ g ∈ U, w767388 w687479 t y ι ((s * (N + i) + 1) * a + 1) c (v688623 t) g := fun i => by
    obtain ⟨c, q⟩ := hK' i I
    obtain ⟨U, c', u1, w780697, w991243⟩ := w258468.w069090.V.v392561 w499190 (v688623 t) al (q L ι w857491)
    rw [wt] at w991243
    exact ⟨U, c', u1, by rw [w780697, w584077, w821985], w991243⟩
  choose 𝒦 c w456038 w475049 w303567 using this
  choose M' a1 a2 a3 using fun i => v122109 w715666 lim hW f₀ f₁ f₂ un fU (w413455 i) w249025 w524152 (w456038 i) s0 w022064.ge (cl i) (w475049 i) (w303567 i) hM
  refine ⟨⨆ i, M' i, fg_iSup _ a1, fun g hg => ?_, ?_⟩
  · have : ⨆ i, M' i ≤ w544286 w687479 (a + 1) t y ι ((card τ + 1) * (a + 1)) (v688623 t) ⊓ (pm ι (w392597 D (a + 1))).restrictScalars w687479 :=
      iSup_le fun i g x => ⟨w228733.2 (a2 i g x).1, (a2 i g x).2⟩
    exact ⟨w228733.1 (this hg).1, (this hg).2⟩
  · unfold w213904 at a3
    filter_upwards [eventually_all.2 a3, ex, w669737] with p u q w669737 pm _ T hT
    obtain ⟨_, C, j, i, F, c1, c2, w915672, w905775, -, e⟩ := q pm
    rw [e] at hT
    exact (u i C j c1 c2 (F₀ p) (fun g m => (w983202 p g m).2) F w915672 w905775 (w669737 pm) T hT).trans (span_mono fun a u => ⟨u.1, u.2.imp fun _ v => ⟨mem_iSup_of_mem _ v.1, v.2⟩⟩)
end w258468.w496427.V
