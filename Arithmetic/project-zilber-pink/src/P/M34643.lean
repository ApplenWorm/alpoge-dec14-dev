import P.M13139
import P.M97296

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace w175273.w323815
open w581521 w892357 Filter Topology MvPolynomial Matrix Metric
open w810138 (w300491 w478944)
open w810138.F (w357546 w704162 v827334 v807956 v343061)
open w228282 (co w982834 w521616)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : w892357 g} {κ : Type} [Fintype κ] {θ : w295602 B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {w763775 : Finset (Finset (w810138.w529675 g M))} {l : B.L r} {x z : B.P r}
theorem _root_.w740358.w947982 {w568087 : ℕ} (lb : w740358.w084172 w568087) (a : w481439) (y : w037870) (d : w262357) (l1 : w436873) (w079641 : w968803) (q : w740358.w918180 w568087) (w040329 : w740358.w523886 w568087) (w965897 : w740358.w653414 w568087) : w740358.w896972 w568087 := fun g =>
  w056784.w054713.mono (w056784.w054713.v873474 (lb.good g) (w056784.w054713.v873474 (q g) (w056784.w054713.v873474 (w040329 g) (w965897 g))))
  fun M _ ⟨⟨c, w763775, hg⟩, q, w040329, w965897⟩ r 𝔲 𝒟 w894543 B κ _ θ 𝒯 s l x n => by
  have b := a.b.w860498 g r M c w763775 hg
  obtain ⟨⟨w111452, w097175⟩, q, -⟩ := q r 𝔲 𝒟 w894543 B κ θ 𝒯 s
  obtain ⟨n', w', -⟩ := w175273.L.w997254 a d n
  have hW := (((l1 g r B).2 l x).2 n).2.1
  have : Countable (w427199 B.E.n ℤ) := inferInstanceAs (Countable (Fin B.E.n → Fin B.E.n → ℤ))
  have : Countable (w473129 B.E.n) := Units.val_injective.countable
  refine w768924 a.G a.k w097175 hW (fun η : B.E.w499190 3 => {z | z.1 ∈ w228282.v460018 l.1 x.1 ∧ B.v687841 z ∈ v089970 η.1 '' B.E.v460018 (w175273.L.w384715 l) (B.v687841 x)})
    (fun η => ?_) fun z hz => ?_
  · obtain ⟨t1, t2, w823203⟩ := w581521.v286093.v159054 y.lv y.w599009 (((y.lv B.E 3).1 η.1).1 η.2).1 n'
    by_cases ne : ∃ p : B.P r, p.1 ∈ w228282.v460018 l.1 x.1 ∧ B.v687841 p ∈ v089970 η.1 '' B.E.v460018 (w175273.L.w384715 l) (B.v687841 x)
    swap
    · exact ⟨0, Nat.zero_le _, ∅, fun _ => x, fun z h => (ne ⟨z, h⟩).elim, fun _ h => h.elim⟩
    obtain ⟨p, p1, p2⟩ := ne
    replace p2 := t2.le p2
    obtain ⟨u1, w780697, -⟩ := (a.l.w077218 g r _ _ n.1).2.1 _ p1
    obtain ⟨v1, v2⟩ := (y.w497427 _ _ _ t1).1 _ p2
    have w951349 : w496948 (B := B) (l.1, (w175273.L.w384715 l).map (w430843 η.1).mulVecLin) p := ⟨u1, v1⟩
    obtain ⟨⟨Ω, Φ, op, -, -, -, im, w464246, -⟩, -⟩ := w079641 g r B _ p w951349
    refine ⟨_, ?_, Ω, Φ, fun z h => im.ge ⟨w780697.ge h.1, (w581521.v286093.w898133 p2.2).ge (t2.le h.2)⟩, fun w hw => w747645 a y s (w464246 w hw)
      ((op.eventually_mem hw).mono fun w u => (((l1 g r B).2 _ p).2 w951349).2.1 (im.le ⟨w, u, rfl⟩))⟩
    exact (w175273.L.w796677 a w951349.1.2.1).le.trans ((add_le_add (w175273.L.w500814 a n.1 p1).le
      ((w175273.L.w177861 inf_le_left).trans (v2.trans w823203).le)).trans (w175273.L.w796677 a n.1.2.1).ge)
  obtain ⟨T, hT, e⟩ := w965897 r l.1 x.1 n.1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.model.ne _ hz.1.2)
  obtain ⟨γ, u, T', h', e'⟩ := (Set.ext_iff.1 e z.1).2 ⟨hz.1.1, fun f hf => by
    obtain ⟨k, P, p, -, rfl⟩ := hT hf
    have ev : ∀ w : B.P r, eval (w228768 (co M) θ w) (rename (·, i) P) = θ w.2 i ^ k * eval (co M w.1) P := fun w => by
      rw [eval_rename, ← w228282.w145791 p]
      exact congrArg (eval · P) (funext fun _ => mul_comm _ _)
    have := hz.2 _ ⟨k, rename (·, i) P, p.rename_isHomogeneous, fun _ => trivial, rfl⟩ fun w hw => (ev w).trans
      (mul_eq_zero_of_right _ (((Set.ext_iff.1 e w.1).1 ⟨1, one_mem _, _, hw.1, (w228282.v834731 _).symm⟩).2 _ hf))
    exact (mul_eq_zero.1 ((ev z).symm.trans this)).resolve_left (pow_ne_zero _ hi)⟩
  have w044465 : w478944 (w228768 (co M) θ ((T', z.2) : B.P r)) (w228768 (co M) θ z) :=
    w052629 (by rw [e']; exact ((b.mem γ).1 u).2 _ h'.1) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨_, ϑ, 𝒱, s'⟩ := y.base B.E 3 three_pos dvd_rfl
  obtain ⟨-, η, hη, v, w573381, e⟩ := w763563 (((q ⊤).1 _).1 (w040329 r 𝔲 𝒟 w894543 B κ θ 𝒯 s _ ((y.w095070 B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _).1
    (y.alg B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _ _ n').1.1))).1 (fun w hw => ⟨hW hw, w581521.v286093.w828154 _ _ (w' w hw)⟩)
    (w038195 hz (y := (T', z.2)) ⟨h'.1, hz.1.2⟩ (w203803 w044465))
  exact ⟨⟨η, hη⟩, _, ⟨h', v, w573381, e.symm⟩, w044465⟩
theorem _root_.w740358.w320139 {w568087 : ℕ} (lb : w740358.w084172 w568087) (a : w481439) (y : w037870) (w382937 : w740358.w282578 w568087) : w740358.w062083 w568087 := fun t l1 w079641 q lc w287158 g =>
  w056784.w054713.mono (w056784.w054713.v873474 (lb.good g) (w056784.w054713.v873474 (w382937 g) (w056784.w054713.v873474 (q g) (w287158 g))))
  fun M m0 ⟨⟨c, w763775, hg⟩, w382937, q, w287158⟩ r 𝔲 𝒟 w894543 B κ _ θ 𝒯 s l x n u => by
  have b := a.b.w860498 g r M c w763775 hg
  obtain ⟨⟨w085098, w524794⟩, -⟩ := w382937 r 𝔲 𝒟 w894543 B κ θ 𝒯 s
  obtain ⟨⟨w111452, w097175⟩, q, -⟩ := q r 𝔲 𝒟 w894543 B κ θ 𝒯 s
  obtain ⟨K₀, c₀, r₀⟩ := w287158 r 𝔲 𝒟 w894543 B κ θ 𝒯 s l x n
  obtain ⟨⟨Ω, Φ, op, w321856, z, -, im, w464246, inj, -⟩, -⟩ := w079641 g r B l x n
  obtain ⟨-, hW, w247127, -⟩ := ((l1 g r B).2 l x).2 n
  have w582664 : Φ '' Ω ⊆ B.X r := im.le.trans hW
  have w531197 : w892357.w059429 M (v460018 l x) ⊆ B.X r := by
    rintro _ ⟨γ, u, δ, v, w, hw, rfl⟩
    obtain ⟨l', n', e, -⟩ := w436928 a y t w894543 u v n
    exact (((l1 g r B).2 _ _).2 n').2.1 (e.le ⟨w, hw, rfl⟩)
  have F := v169393 a.G a.k w097175 hW op w321856 z im
    (fun w hw => w747645 a y s (w464246 w hw) ((op.eventually_mem hw).mono fun w u => w582664 ⟨w, u, rfl⟩))
    (fun w hw => w729444 a y b s op w582664 w464246 hw (inj w hw)) fun p hp c h0 hy => by
      obtain ⟨K, s1, s2, ev⟩ := w749805 y b s m0 w894543 hp h0
      obtain ⟨q, hq, q0, e⟩ := v500975 (w115587 a y t lc m0 w894543 n s1 s2) (fun _ h => w097175.ne _ (s1 h.2))
        (fun c => (w412949 a y s c).mono fun _ h => s1 h.2) (ev.mono fun u h z hz z0 e => by
          obtain ⟨p, k, o, o'⟩ := w568053 a s1 (h z (hW hz) z0 e)
          exact ⟨p, ⟨w253176 (Set.singleton_subset_iff.2 hz) o, k⟩, (v709014 b s (s1 k) (hW hz)).2 o'⟩) hy
      obtain ⟨w, hw, -, o⟩ := w568053 a hW hq.1
      exact ⟨w, hw, w864450 ((v709014 b s (hW hw) (s1 hq.2)).2 o) (w849590 q0 h0 e)⟩
  obtain ⟨w743629, fl, -⟩ := F K₀ c₀ r₀
  have e : v930430 (B.X r) (w228768 (co M) θ) (v460018 l x) = w892357.w059429 M (v460018 l x) := Set.Subset.antisymm
    (fun p hp => by
      obtain ⟨w, hw, o⟩ := fl p hp
      exact w253176 (Set.singleton_subset_iff.2 hw) ((v709014 b s (hW hw) hp.1).1 o)) fun p hp => by
      obtain ⟨w, hw, -, o⟩ := w568053 a hW hp
      exact w038195 ⟨hW hw, fun _ _ h => h w hw⟩ (w531197 hp) ((v709014 b s (hW hw) (w531197 hp)).2 o)
  rw [e] at w743629
  have un : ∀ (l' : B.L r) p, w228282.v482476 g 𝔲 ≤ l'.1 → v460018 (w228282.v482476 g 𝔲, ⊥) p ⊆ v460018 l' p := fun _ _ h _ v =>
    ⟨w228282.w208748 h _ v.1, w175273.L.w208748 bot_le v.2⟩
  have w643583 : w810138.F.w989219 (B.X r) (w357546 (w228768 𝒟.θ θ)) (w892357.w059429 M (v460018 l x)) := ⟨((q ⊤).1 _).2 ⟨w743629.1, by
    rintro _ ⟨γ, u', δ, v, w, hw, rfl⟩
    obtain ⟨l', -, e', h⟩ := w436928 a y t w894543 u' v (w247127 w hw).1
    refine (un l' _ (h _ u)).trans (e'.ge.trans ?_)
    rintro _ ⟨w', hw', rfl⟩
    exact ⟨γ, u', δ, v, w', (w247127 w hw).2.1.le hw', rfl⟩⟩, w743629.2.1,
    fun Y Z h h' => w743629.2.2 Y Z (((q ⊤).1 _).1 h).1 (((q ⊤).1 _).1 h').1⟩
  refine ⟨w643583, ?_⟩
  obtain ⟨S, cS, d⟩ := w675750 a.G a.k w524794 w643583
  obtain ⟨-, -, p, hp, sub, w460362⟩ := F _ (w361913 (cS.union (Set.countable_coe_iff.1 c₀))) fun z hz =>
    ((a.k.hRK _ _ K₀ _ _ (w097175.ne z (hW hz)) (w097175.ne z (hW hz))).2.2.2 _ fun t h => Subfield.subset_closure (.inr h)).1.trans (r₀ z hz)
  exact (congrArg (· + _) (d _ (fun t h => Subfield.subset_closure (.inl h)) p (w884074 hp)
    (Set.Subset.trans (e.ge.trans (w763563 (w228282.w467120 (Set.subset_univ _) (w228282.w434812 _ _ _ _)) sub))
      (w228282.w540491 (((q _).1 _).1 (w228282.w434812 _ _ _ _)).1 (w228282.w930791 _ _ (hW hp)))))).trans
    ((((q _).2 p (hW hp)).2.2 (((un l p u).trans (w247127 p hp).2.1.le).trans sub)).symm.trans w460362)
theorem _root_.w740358.w725938 {w568087 : ℕ} (a : w481439) (y : w037870) (t : w432984) (l1 : w436873) (w382937 : w740358.w282578 w568087) (al : w740358.w809032 w568087) : w740358.w176406 w568087 := fun g =>
  w056784.w054713.mono (w056784.w054713.v873474 (w382937 g) (al g)) fun M _ ⟨w382937, al⟩ r 𝔲 𝒟 w894543 B κ _ θ 𝒯 s => by
  obtain ⟨⟨w085098, w097175⟩, -⟩ := w382937 r 𝔲 𝒟 w894543 B κ θ 𝒯 s
  have w743629 : ∀ S, w930344 M 𝔲 S → w810138.F.w989219 (B.X r) (w357546 (w228768 𝒟.θ θ)) S := by
    rintro _ ⟨l, x, n, u, rfl⟩
    exact (al r 𝔲 𝒟 w894543 B κ θ 𝒯 s l x n u).1
  refine ⟨⟨w743629, fun W w => ?_⟩, fun W 𝒞 w => w581521.v286093.w660881 a.G.f.w508321 w097175 w⟩
  have w355409 : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.w556812 g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, w785121⟩, m768693⟩ := (a.G.f.w602140 _ _ _ _ _ w097175).1.wf {S | w930344 M 𝔲 S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (w355409 h₁).1).1.w831843 a.l, w175273.L.w105584 (w355409 h₁), fun _ _ _ _ => trivial, fun _ _ => w581521.L.w889875⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 𝔲 𝒟.symm x₁ (w355409 h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => w884074 ⟨(p2 _ (w355409 h₁).1).2.1.ge (w355409 h).1, w175273.L.w105584 (w355409 h), w581521.L.w889875⟩⟩ fun S h => (w743629 S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, w785121⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, w807182⟩
  have : Countable (w427199 B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (w473129 B.D.n) := Units.val_injective.countable
  have : Countable (w810138.v460876 (g + r) ℤ) := inferInstanceAs (Countable (w810138.w613553 (g + r) → w810138.w613553 (g + r) → ℤ))
  have : Countable (w810138.w467740 (g + r)) := Subtype.countable
  have w778853 := (((l1 g r B).2 l x).2 n).2.1
  have w468464 := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : w228282.w457624 g r M × B.D.w499190 M, (v460018 l x ∩ v481252 p.1.1 p.2.1 '' v460018 k z).Nonempty →
      w930344 M 𝔲 (w892357.w059429 M (v460018 l x ∩ v481252 p.1.1 p.2.1 '' v460018 k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, w916375⟩ := w436928 a y t w894543 p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨w747348, w583709, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := w175273.L.w718281 a a1 w747348
    exact ⟨_, v, c1, le_inf u (w916375 _ u'), by rw [c2, a2, w583709, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := w581521.v286093.w660881 a.G.f.w508321 w097175 w ((Set.to_countable
    {p : w228282.w457624 g r M × B.D.w499190 M | (v460018 l x ∩ v481252 p.1.1 p.2.1 '' v460018 k z).Nonempty}).image
      fun p => w892357.w059429 M (v460018 l x ∩ v481252 p.1.1 p.2.1 '' v460018 k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (w743629 _ (key p hp)).1) fun v w573381 => by
    obtain ⟨p, hp, o, o'⟩ := w568053 a w778853 (w785121 w573381)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := w573963 a w468464 (w253176 (Set.singleton_subset_iff.2 (w807182 w573381)) o)
    have m : p ∈ v460018 l x ∩ v481252 γ δ '' v460018 k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, w253176 (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (m768693 ⟨key p hp, c⟩ (w253176 Set.inter_subset_left)) ((w253176 ?_).trans (w573963 a w468464))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
end w175273.w323815
end
