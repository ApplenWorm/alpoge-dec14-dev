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
  (v747052.Sub.w702029 f).monotone_l h

theorem w676411 (f : M.w775052) (A : M.Sub ι) : A.v945542 (-f) = A.v945542 f := by
  refine v747052.Sub.ext fun y => ?_
  simp only [v747052.Sub.w046610]
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨-x, A.1.neg_mem hx, by funext i; simp⟩

theorem w571547 (f g : M.w775052) :
    (⊤ : M.Sub ι).v945542 (f * g) ≤ (⊤ : M.Sub ι).v945542 f :=
  (v747052.Sub.w135733 f g ⊤).trans_le (w316784 f le_top)

theorem w924329 {f : M.w775052} : (⊤ : M.Sub Unit).v945542 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ v747052.Sub.w661116 _⟩
  have hw :=
    v747052.Sub.w432579.1 h.le _ (v747052.Sub.w046610.2 ⟨fun _ : Unit => w, v747052.Sub.v900321 _, rfl⟩)
  exact congrFun (v747052.Sub.v860310.1 hw) ()

theorem w575873 (f : M.w775052) :
    (⊤ : M.Sub ι).v945542 f = ((⊤ : M.Sub Unit).v945542 f).pow ι := by
  simpa using v747052.Sub.w391330 (ι := ι) f ⊤

theorem w104730 {e : M.w775052} (he : e * e = e) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).v945542 e).1) (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := v747052.Sub.w046610.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem w471990 {e e' : M.w775052} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).v945542 e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := v747052.Sub.w046610.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem w651581 {e e' : M.w775052} (he : e * e = e) (w681963 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) :
    (⊤ : M.Sub ι).v945542 (e + e') = (⊤ : M.Sub ι).v945542 e ⊔ (⊤ : M.Sub ι).v945542 e' ∧
      (⊤ : M.Sub ι).v945542 e ⊓ (⊤ : M.Sub ι).v945542 e' = ⊥ := by
  refine ⟨le_antisymm (v747052.Sub.w588601 _ _ _) (sup_le ?_ ?_), eq_bot_iff.2 ?_⟩ <;>
    refine v747052.Sub.w432579.2 fun x hx => ?_
  · exact v747052.Sub.w046610.2 ⟨x, v747052.Sub.v900321 _, funext fun i => by
      simp [w104730 he hx, w471990 h' hx]⟩
  · exact v747052.Sub.w046610.2 ⟨x, v747052.Sub.v900321 _, funext fun i => by
      simp [w104730 w681963 hx, w471990 h hx]⟩
  · rw [v747052.Sub.v695908] at hx
    exact v747052.Sub.v860310.2 (funext fun i =>
      (w104730 he hx.1 i).symm.trans (w471990 h hx.2 i))

theorem w587067 {f : M.w775052} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ w884235 f ⊥ = ⊥ := by
  refine eq_bot_iff.2 (v747052.Sub.w432579.2 fun x hx => v747052.Sub.v860310.2 (funext fun i => hf ?_))
  rw [v747052.Sub.v695908, v747052.Sub.w100211, v747052.Sub.v860310] at hx
  simpa using congrFun hx.2 i

theorem w215379 (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.w775052, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have uniq : ∀ x ∈ Γ.1, ∀ y ∈ Γ.1, x (.inl ()) = y (.inl ()) → x (.inr ()) = y (.inr ()) :=
    fun x hx y hy hxy => by simpa [sub_eq_zero] using single _ (Γ.1.sub_mem hx hy) (by simp [hxy])
  choose c hc w351557 using total
  let g : M.W →ₗ[R] M.W :=
    { toFun := fun w => c w (.inr ())
      map_add' := fun a b => by
        simpa using uniq _ (hc (a + b)) _ (Γ.1.add_mem (hc a) (hc b)) (by simp [w351557])
      map_smul' := fun r a => by
        simpa using uniq _ (hc (r • a)) _ (Γ.1.smul_mem r (hc a)) (by simp [w351557]) }
  have key : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = g (x (.inl ())) := fun x =>
    ⟨fun hx => uniq x hx _ (hc _) (w351557 _).symm, fun hx => by
      convert hc (x (.inl ()))
      ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      exacts [(w351557 _).symm, hx]⟩
  exact ⟨⟨g, Γ.1, Γ.2, key⟩, key⟩

theorem w718283 (f : M.w775052) : (v076777 f).map (w996693 R Sum.inl) = (⊤ : M.Sub Unit) := by
  refine eq_top_iff.2 (v747052.Sub.w432579.2 fun y _ =>
    v747052.Sub.w708436.2 ⟨Sum.elim y fun _ => f.1 (y ()), v747052.v714250.2 rfl, rfl⟩)

theorem w919451 (f g : M.w775052) :
    (v076777 f ⊓ v076777 g).map (w996693 R Sum.inl) = (⊥ : M.Sub Unit).w884235 (f - g) := by
  refine v747052.Sub.ext fun y => ?_
  rw [v747052.Sub.w708436, v747052.Sub.w100211, v747052.Sub.v860310]
  simp only [v747052.Sub.v695908, v747052.v714250]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact funext fun _ => show f.1 _ - g.1 _ = 0 from sub_eq_zero.2 (h1.symm.trans h2)
  · exact fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), ⟨rfl, sub_eq_zero.1 (congrFun hy ())⟩, rfl⟩
end Elements

section w674033
variable {R : Type} [CommRing R] {M : w322504.{u} R} {ι : Type} [Fintype ι]

theorem w617414 (A B : M.Sub ι) : w553964 (A ⊔ B) ≤ w553964 A + w553964 B := by
  linarith [w863387 A B, w847496 (A ⊓ B)]

theorem w047163 (f : M.tov747052.w775052) (S : M.Sub ι) : w553964 (M := M) (S.v945542 f) ≤ w553964 S := by
  linarith [w193360 f S, w847496 (S ⊓ v747052.Sub.w884235 f ⊥)]

theorem w345205 {f : M.tov747052.w775052} (hf : Function.Injective f.1) (S : M.Sub ι) :
    w553964 (M := M) (S.v945542 f) = w553964 S := by
  simpa [w587067 hf, w629957] using (w193360 f S).symm

theorem w238737 {f : M.tov747052.w775052} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ v076777 f) :
    w553964 (G.map (w996693 R Sum.inl) : M.Sub Unit) = w553964 G := by
  have hk : G ⊓ v747052.Sub.v663963 (w996693 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := by
    refine eq_bot_iff.2 (v747052.Sub.w432579.2 fun x hx => v747052.Sub.v860310.2 ?_)
    rw [v747052.Sub.v695908, v747052.Sub.w336600, v747052.Sub.v860310] at hx
    have h0 : x (.inl ()) = 0 := congrFun hx.2 ()
    have h1 := v747052.v714250.1 (v747052.Sub.w432579.1 h _ hx.1)
    ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp [h1, h0]
  rw [w361357 (w996693 R Sum.inl) G, hk, w629957, add_zero]

theorem w923097 (f : M.tov747052.w775052) : w553964 (M := M) (v076777 f) = M.v296260 := by
  rw [← w238737 (le_refl (v076777 f)), w718283]
  rfl

theorem w223226 (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : w553964 (Γ.map (w996693 R Sum.inl) : M.Sub Unit) = M.v296260)
    (h₂ : w553964 Γ = M.v296260) : ∃ f : M.tov747052.w775052, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have w441061 : Γ ⊓ v747052.Sub.v663963 (w996693 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    (w481802 bot_le (by rw [w629957]; linarith [w361357 (w996693 R Sum.inl) Γ])).symm
  refine w215379 (M := M.tov747052) Γ (fun w => ?_) (fun x hx h0 => ?_)
  · obtain ⟨x, hx, hxw⟩ := v747052.Sub.w708436.1 (v747052.Sub.w432579.1
      (w481802 le_top h₁.ge).ge _ (v747052.Sub.v900321 fun _ : Unit => w))
    exact ⟨x, hx, congrFun hxw ()⟩
  · have hx' := v747052.Sub.w432579.1 w441061.le x
      (v747052.Sub.v695908.2 ⟨hx, v747052.Sub.w336600.2 (v747052.Sub.v860310.2 (funext fun _ => h0))⟩)
    exact congrFun (v747052.Sub.v860310.1 hx') _

theorem w613616 (f g : M.tov747052.w775052) : w919496.v560712 (L := M.Sub (Unit ⊕ Unit)) (v076777 f) (v076777 g) =
    2 * w553964 ((⊤ : M.Sub Unit).v945542 (f - g) : M.Sub Unit) := by
  have hA := w919451 f g ▸ w238737 (G := v076777 f ⊓ v076777 g) inf_le_left
  have hk := w193360 (f - g) (⊤ : M.Sub Unit)
  rw [top_inf_eq] at hk
  have hm : w553964 (⊤ : M.Sub Unit) = M.v296260 := rfl
  rw [w919496.v560712, w230914, w230914]
  linarith [w863387 (v076777 f) (v076777 g), w923097 f, w923097 g]

theorem w685047 (f g : M.tov747052.w775052) (S : M.Sub ι) :
    w919496.rel (S.v945542 f : M.Sub ι) (S.v945542 g) ≤
    Fintype.card ι * w553964 ((⊤ : M.Sub Unit).v945542 (f - g) : M.Sub Unit) := by
  have hAB : (S.v945542 f : M.Sub ι) ≤ S.v945542 g ⊔ (⊤ : M.Sub ι).v945542 (f - g) := by
    simpa using (v747052.Sub.w588601 g (f - g) S).trans (sup_le_sup_left (w316784 _ le_top) _)
  have hC := w814998 (M := M) (ι := ι) ((⊤ : M.Sub Unit).v945542 (f - g))
  rw [← w575873] at hC
  rw [w919496.rel, w230914, w230914]
  linarith [w863387 (S.v945542 f : M.Sub ι) (S.v945542 g), w168669 (sup_le hAB le_sup_left),
    w617414 (S.v945542 g : M.Sub ι) ((⊤ : M.Sub ι).v945542 (f - g))]

theorem w645728 (f : ℕ → M.tov747052.w775052)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, w553964 (Sub.v945542 (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.tov747052.w775052,
      Tendsto (fun n => w553964 (Sub.v945542 (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, hΓ⟩ := w919496.w645728 (fun n => (v076777 (f n) : M.Sub (Unit ⊕ Unit))) fun ε hε => by
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm n hn => by simp only [w613616]; linarith [hN m hm n hn]⟩
  have hm : w553964 (⊤ : M.Sub Unit) = M.v296260 := rfl
  have hd : ∀ n, |M.v296260 - w553964 Γ| ≤ w919496.v560712 (L := M.Sub (Unit ⊕ Unit)) (v076777 (f n)) Γ :=
    fun n => by simpa [w230914, w923097] using w919496.w318761 (v076777 (f n)) Γ
  have hd' : ∀ n, M.v296260 - w553964 (Γ.map (w996693 R Sum.inl) : M.Sub Unit) ≤
      w919496.v560712 (L := M.Sub (Unit ⊕ Unit)) (v076777 (f n)) Γ := fun n => by
    have h1 := w922967 (w996693 R Sum.inl) (v076777 (f n)) Γ
    rw [w718283, w217093 le_top] at h1
    linarith
  have e₂ : w553964 Γ = M.v296260 := by linarith [abs_nonpos_iff.1 (ge_of_tendsto' hΓ hd)]
  have e₁ : w553964 (Γ.map (w996693 R Sum.inl) : M.Sub Unit) = M.v296260 :=
    le_antisymm (w168669 le_top) (by linarith [ge_of_tendsto' hΓ hd'])
  obtain ⟨g, hg⟩ := w223226 Γ e₁ e₂
  have w044346 : v076777 g = Γ := v747052.Sub.ext fun x => by rw [v747052.v714250, hg]
  exact ⟨g, by simpa [← w044346, w613616] using hΓ.div_const 2⟩
end w674033

end w357961.w904066
