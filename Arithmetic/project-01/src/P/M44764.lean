import P.M17918
import P.M47785

set_option autoImplicit false
noncomputable section
namespace w675311.C
open MvPolynomial w419881 w419881.w688233 w419881.w351627 w341306.w618655.w935852 w675311.E
attribute [local irreducible] v015178 w300491 w309431 w193074 w418122 w063846 w568236 v838904

theorem w376099 : w202431 → w940665 := by
  intro o Γ J _ _ t N G hN hG n d m e hn hd hm he
  have K : w032377 := o.tow806945.tow032377
  have y := w616670 K hN
  obtain ⟨s, sg⟩ := o.w076596.2 Γ J t N G hN hG
  constructor
  · have a1 := w139685 K y (Φ := fun a x => x ∈ {x | w300491 (G a) x}) fun Δ σ c x hx => v509008 K (w864074 K c y) (S := fun b => {x | w300491 (G (σ b)) x}) (pS K c s) hx
    have a2 := o.w282105.2.2 Γ (fun _ => Fin 2) (v979193 K Γ) N e (fun a q => ¬ ((∀ x ∈ {x | w300491 (G a) x}, eval x (q 0 * q 1) = 0) →
      (∀ x ∈ {x | w300491 (G a) x}, eval x (q 0) = 0) ∨ ∀ x ∈ {x | w300491 (G a) x}, eval x (q 1) = 0)) hN he fun Δ σ q c hq => by
        have q0 := w255218.w318146 K (G := q) hq (w685942 Δ (0 : Fin 2))
        have w087246 := w255218.w318146 K (G := q) hq (w685942 Δ (1 : Fin 2))
        have v := fun f hf => w255218.w684590 K (w864074 K c y) (S := fun b => {x | w300491 (G (σ b)) x}) (pS K c s) (f := f) hf
        exact v713283 K (v825352 K (v _ (w153602 K q0 w087246)) (w179868 K (v _ q0) (v _ w087246)))
    exact v694194 (w464246 K a1 (v713283 K a2)) fun a => and_congr Iff.rfl ⟨fun H ⟨q, u, v⟩ => v (H (q 0) (q 1) (u 0) (u 1)),
      fun H p q u v => by_contra fun w => H ⟨![p, q], Fin.forall_fin_two.2 ⟨u, v⟩, w⟩⟩
  have n1 : w417231 Γ fun a => n a + 1 := w317951 K hn (w220534 1)
  have hc : w417231 Γ fun a => N a - (n a + 1) := w588168 K hN n1
  have hb : w417231 Γ fun a => e a + m a * ((N a - (n a + 1)) * (d a - 1)) := w317951 K he (w898308 K hm (w898308 K hc (w588168 K hd (w220534 1))))
  have hE : w417231 Γ fun a => e a + m a * (n a + 1) := w317951 K he (w898308 K hm n1)
  have w563421 := w354098 K t hc
  have w144969 := w354098 K y hc
  have w410407 := w917920 K y w563421
  have w204303 := w616670 K n1
  have hM := w735868.w794211 K (Γ := Γ) (G := fun a (u : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a))) => v015178 (G a) u.1 u.2)
    fun _ σ c _ hu => (w255218.w837989 K c (G := fun a => w939442 (N a - (n a + 1)) (G a)) (sg _ hc) (w255218.w214359 K (J := fun b => J (σ b)) hu :) :)
  have a := o.w282105.2.2 Γ _ (w917920 K w204303 w410407) N _ (fun a q => (∀ r, (q r).IsHomogeneous (e a + m a * ((N a - (n a + 1)) * (d a - 1))) ∧
      ∀ v : (Fin (N a) × (Fin (N a - (n a + 1)) → J a)) × (Fin (N a - (n a + 1)) → Fin (N a)), ∀ x ∈ {x | w300491 (G a) x},
        x v.1.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, r.2)) * eval x (v015178 (G a) v.1.2 v.2) ^ m a =
          x r.2.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, v.1)) * eval x (v015178 (G a) r.2.2 v.2) ^ m a) ∧
      ∃ (x : Fin (N a) → ℂ) (u : _) (w : Fin (n a) → Fin (N a) → ℂ), x ∈ {x | w300491 (G a) x} ∧ (∀ b j, ∑ i, eval x (pderiv i (G a j)) * w b i = 0) ∧
        ∀ c : Fin (n a + 1) → ℂ, ∑ i, c i * eval x (q (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (q (i, u))) * w b j = 0) → c = 0)
    hN hb fun Δ σ q c hq => by
      refine w464246 K (w465623 K (w864074 K c (w917920 K w204303 w410407)) fun Θ τ c' r hr => ?_) (w459039.ex K (w864074 K c y) (w864074 K c w204303) (w864074 K c (w616670 K hn)) (w864074 K c t)
        (g := fun b => G (σ b)) (w255218.w076372 K c (G := G) hG) (S := fun b => {x | w300491 (G (σ b)) x}) (pS K c s) (w864074 K c w410407) (h := q) hq)
      have k := v879687 K c c'
      have p := w735868.w794211 K (Γ := Θ) (G := fun z u => q (τ z) ((r z).1, u)) fun _ _ l _ hu =>
        (w255218.w837989 K (v879687 K c' l) (G := q) hq (w237790 K (w184345 K l (w714907 K hr).1 :) hu :) :)
      exact w464246 K ((o.w282105.1 Θ _ (w864074 K k y)).2 (fun _ => Set.univ) (fun z => q (τ z) (r z)) _ (w255218.w974364 K Θ) (w255218.w837989 K c' (G := q) hq hr :) (w408590 K k hb :)).2.2.1
        (w459039.w733344 K (w864074 K k y) (w864074 K k w563421) (w864074 K k w144969) (S := fun b => {x | w300491 (G (σ (τ b))) x}) (pS K k s) (h := fun z u => q (τ z) ((r z).1, u))
          (M := fun z u => v015178 (G (σ (τ z))) u.1 u.2) p (w255218.w076372 K k (G := fun a u => v015178 (G a) (Prod.fst u) (Prod.snd u)) hM :) (w408590 K k hE :) (w408590 K k hm :)
          (w714907 K hr).2)
  have g : ∀ a (h : Fin (N a) × (Fin (N a - (n a + 1)) → J a) → v288669 (N a) ℂ) u u' κ x, eval x (v569708 (n a) (m a) (e a) (G a) h u u' κ) = 0 ↔
      x u'.1 ^ (e a + m a * (n a + 1)) * eval x (h u) * eval x (v015178 (G a) u'.2 κ) ^ m a =
        x u.1 ^ (e a + m a * (n a + 1)) * eval x (h u') * eval x (v015178 (G a) u.2 κ) ^ m a := fun a h u u' κ x => by
    simp only [v569708, map_sub, map_mul, map_pow, eval_X, sub_eq_zero]
  refine v694194 a fun a => ⟨?_, ?_⟩
  · rintro ⟨h, u, v⟩
    exact ⟨fun r => h r.1 r.2, fun r => (u r.1 r.2).1.totalDegree_le, fun r => ⟨(u r.1 r.2).1, fun w x p =>
      (g a (h r.1) r.2 w.1 w.2 x).1 ((u r.1 r.2).2 w.1 w.2 x p)⟩, v⟩
  · rintro ⟨q, -, u, v⟩
    exact ⟨fun i r => q (i, r), fun i r => ⟨(u (i, r)).1, fun r' κ x p => (g a (fun r => q (i, r)) r r' κ x).2 ((u (i, r)).2 (r', κ) x p)⟩, v⟩
end w675311.C
