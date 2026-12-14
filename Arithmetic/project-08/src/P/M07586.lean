module

public import P.M87874

@[expose] public section

open Filter Topology
noncomputable section
namespace w357961.w904066
universe u
open v747052 v747052.Sub w322504

section Elements
variable {R : Type} [CommRing R] {M : v747052.{u} R} {ι : Type} [Fintype ι]

theorem w316784 (f : M.w775052) {A B : M.Sub ι} (h : A ≤ B) : A.v945542 f ≤ B.v945542 f :=
  (w702029 f).monotone_l h

theorem w676411 (f : M.w775052) (A : M.Sub ι) : A.v945542 (-f) = A.v945542 f := by
  have le : ∀ g : M.w775052, A.v945542 (-g) ≤ A.v945542 g := by
    rintro g _ ⟨x, hx, rfl⟩
    exact (A.v945542 g).1.neg_mem ⟨x, hx, rfl⟩
  exact le_antisymm (le f) (by simpa using le (-f))

theorem w571547 (f g : M.w775052) : (⊤ : M.Sub ι).v945542 (f * g) ≤ (⊤ : M.Sub ι).v945542 f := by
  rw [w135733]
  exact w316784 f le_top

theorem w924329 {f : M.w775052} : (⊤ : M.Sub Unit).v945542 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ w661116 ⊤⟩
  exact congrFun (v860310.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()

theorem w575873 (f : M.w775052) : (⊤ : M.Sub ι).v945542 f = ((⊤ : M.Sub Unit).v945542 f).pow ι := by
  rw [← w391330, w594939]

theorem w104730 {e : M.w775052} (he : e * e = e) {x : ι → M.W} (hx : x ∈ ((⊤ : M.Sub ι).v945542 e).1)
    (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem w471990 {e e' : M.w775052} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).v945542 e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem w651581 {e e' : M.w775052} (he : e * e = e) (w681963 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) : (⊤ : M.Sub ι).v945542 (e + e') = (⊤ : M.Sub ι).v945542 e ⊔ (⊤ : M.Sub ι).v945542 e' ∧
      (⊤ : M.Sub ι).v945542 e ⊓ (⊤ : M.Sub ι).v945542 e' = ⊥ := by
  refine ⟨le_antisymm (w588601 e e' ⊤) (sup_le ?_ ?_), bot_unique fun x hx => v860310.2 (funext fun i => ?_)⟩
  · simpa only [add_mul, he, h', add_zero] using w571547 (ι := ι) (e + e') e
  · simpa only [add_mul, w681963, h, zero_add] using w571547 (ι := ι) (e + e') e'
  · exact (w104730 he hx.1 i).symm.trans (w471990 h hx.2 i)

theorem w587067 {f : M.w775052} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ w884235 f ⊥ = ⊥ :=
  bot_unique fun _ hx => v860310.2 <| funext fun i =>
    hf ((congrFun (v860310.1 (w100211.1 hx.2)) i).trans (map_zero f.1).symm)

theorem w215379 (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.w775052, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  choose p mem fst using total
  have value : ∀ x ∈ Γ.1, x (.inr ()) = p (x (.inl ())) (.inr ()) := fun x hx =>
    sub_eq_zero.1 (single _ (Γ.1.sub_mem hx (mem _)) (sub_eq_zero.2 (fst _).symm))
  let f : M.W →ₗ[R] M.W :=
    { toFun w := p w (.inr ())
      map_add' v w := by
        have := value _ (Γ.1.add_mem (mem v) (mem w))
        rw [Pi.add_apply, Pi.add_apply, fst, fst] at this
        exact this.symm
      map_smul' c w := by
        have := value _ (Γ.1.smul_mem c (mem w))
        rw [Pi.smul_apply, Pi.smul_apply, fst] at this
        exact this.symm }
  have graph : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ())) := fun x => ⟨value x, fun h => by
    have w118672 : x = p (x (.inl ())) := funext fun
      | .inl () => (fst _).symm
      | .inr () => h
    exact w118672 ▸ mem _⟩
  exact ⟨⟨f, Γ.1, Γ.2, graph⟩, graph⟩

theorem w718283 (f : M.w775052) : (v076777 f).map (w996693 R Sum.inl) = (⊤ : M.Sub Unit) :=
  top_unique fun y _ => w708436.2 ⟨Sum.elim y fun _ => f.1 (y ()), v714250.2 rfl, rfl⟩

theorem w919451 (f g : M.w775052) :
    (v076777 f ⊓ v076777 g).map (w996693 R Sum.inl) = (⊥ : M.Sub Unit).w884235 (f - g) := by
  refine Sub.ext fun y => w708436.trans ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact v860310.2 (funext fun _ => sub_eq_zero.2 ((v714250.1 hx.1).symm.trans (v714250.1 hx.2)))
  · exact ⟨Sum.elim y fun _ => f.1 (y ()), ⟨v714250.2 rfl, v714250.2
      (sub_eq_zero.1 (congrFun (v860310.1 (w100211.1 hy)) ()))⟩, rfl⟩
end Elements

section w674033
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι : Type} [Fintype ι]

theorem w617414 (A B : M.Sub ι) : w553964 (A ⊔ B) ≤ w553964 A + w553964 B := by
  linarith [w863387 A B, w847496 (A ⊓ B)]

theorem w047163 (f : M.tov747052.w775052) (S : M.Sub ι) : w553964 (M := M) (S.v945542 f) ≤ w553964 S := by
  linarith [w193360 f S, w847496 (M := M) (S ⊓ w884235 f ⊥)]

theorem w345205 {f : M.tov747052.w775052} (hf : Function.Injective f.1) (S : M.Sub ι) :
    w553964 (M := M) (S.v945542 f) = w553964 S := by
  rw [w193360 f S, w587067 hf, w629957, add_zero]

theorem w223226 (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : w553964 (Γ.map (w996693 R Sum.inl) : M.Sub Unit) = M.v296260)
    (h₂ : w553964 Γ = M.v296260) : ∃ f : M.tov747052.w775052, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have w069986 : (Γ.map (w996693 R Sum.inl) : M.Sub Unit) = ⊤ := w694147.w614521 (L := M.Sub Unit) h₁.ge
  have split := w361357 (w996693 R (Sum.inl : Unit → Unit ⊕ Unit)) Γ
  have ker : Γ ⊓ Sub.v663963 (w996693 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    w694147.w974805 (L := M.Sub (Unit ⊕ Unit)) (by rw [w230914]; linarith)
  refine w215379 Γ (fun w => ?_) fun x hx h => ?_
  · obtain ⟨x, hx, e⟩ := w708436.1 (w069986.ge (v900321 fun _ => w))
    exact ⟨x, hx, congrFun e ()⟩
  · exact congrFun (v860310.1 (ker.le ⟨hx, w336600.2 (v860310.2 (funext fun _ => h))⟩)) _

theorem w238737 {f : M.tov747052.w775052} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ v076777 f) :
    w553964 (G.map (w996693 R Sum.inl) : M.Sub Unit) = w553964 G := by
  have ker : G ⊓ Sub.v663963 (w996693 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := bot_unique fun x hx => by
    have fst : x (.inl ()) = 0 := congrFun (v860310.1 (w336600.1 hx.2)) ()
    refine v860310.2 (funext fun
      | .inl () => fst
      | .inr () => by rw [v714250.1 (h hx.1), fst, map_zero]; rfl)
  rw [w361357 (w996693 R (Sum.inl : Unit → Unit ⊕ Unit)) G, ker, w629957, add_zero]

theorem w923097 (f : M.tov747052.w775052) : w553964 (M := M) (v076777 f) = M.v296260 := by
  rw [← w238737 le_rfl, w718283, w322504.v296260]

theorem w613616 (f g : M.tov747052.w775052) : w919496.v560712 (L := M.Sub (Unit ⊕ Unit)) (v076777 f) (v076777 g) =
    2 * w553964 ((⊤ : M.Sub Unit).v945542 (f - g) : M.Sub Unit) := by
  have meet := w238737 (M := M) (inf_le_left : v076777 f ⊓ v076777 g ≤ v076777 f)
  have w391512 := w863387 (M := M) (v076777 f) (v076777 g)
  have rank := w193360 (f - g) (⊤ : M.Sub Unit)
  rw [w919451] at meet
  rw [w923097, w923097, w322504.v296260] at w391512
  rw [top_inf_eq] at rank
  rw [w919496.v560712, w230914, w230914]
  linarith

theorem w685047 (f g : M.tov747052.w775052) (S : M.Sub ι) : w919496.rel (S.v945542 f : M.Sub ι) (S.v945542 g) ≤
    Fintype.card ι * w553964 ((⊤ : M.Sub Unit).v945542 (f - g) : M.Sub Unit) := by
  have le : S.v945542 f ≤ S.v945542 g ⊔ (⊤ : M.Sub ι).v945542 (f - g) := by
    have := w588601 g (f - g) S
    rw [add_sub_cancel] at this
    exact this.trans (sup_le_sup_left (w316784 _ le_top) _)
  have := (w168669 (M := M) (sup_le le le_sup_left)).trans (w617414 _ _)
  rw [w575873, w814998] at this
  rw [w919496.w759258, w230914, w230914]
  linarith

theorem w645728 (f : ℕ → M.tov747052.w775052)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, w553964 (Sub.v945542 (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.tov747052.w775052, Tendsto (fun n => w553964 (Sub.v945542 (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, lim⟩ := w919496.w645728 (L := M.Sub (Unit ⊕ Unit)) (fun n => v076777 (f n)) fun ε hε =>
    (h _ (half_pos hε)).imp fun N hN m hm n hn => by linarith [w613616 (f m) (f n), hN m hm n hn]
  have length : w553964 Γ = M.v296260 := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => ?_)).symm
    simpa only [w230914, w923097] using w919496.w318761 (L := M.Sub _) (v076777 (f n)) Γ
  have w069986 : w553964 (Γ.map (w996693 R Sum.inl) : M.Sub Unit) = M.v296260 := by
    refine (abs_sub_nonpos.1 (ge_of_tendsto' lim fun n => le_trans ?_ (w922967 (w996693 R Sum.inl) _ Γ))).symm
    rw [w718283]
    exact w919496.w318761 (L := M.Sub Unit) ⊤ (Γ.map (w996693 R Sum.inl))
  obtain ⟨g, hg⟩ := w223226 Γ w069986 length
  obtain rfl : Γ = v076777 g := Sub.ext fun x => (hg x).trans v714250.symm
  simp only [w613616] at lim
  exact ⟨g, by simpa using lim.const_mul 2⁻¹⟩
end w674033

end w357961.w904066
