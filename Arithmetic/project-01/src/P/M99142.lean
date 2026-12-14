import P.M83250
import P.M77238
set_option autoImplicit false

noncomputable section
namespace w249175.P
open CategoryTheory AlgebraicGeometry w217432 w239205.T w242173.K w123946 w892023 w357067 w357067.w664428 Matrix

theorem w922584.v957874 (w051849 : w249175.w826379) {K : w186652} [NumberField K] {A : w439130.w611278.w864268 K} {m : ℕ} {c : v106995 A m} (s : w329807 c) (f : w707904 A) (hf : IsMonHom f) :
    push f 0 = 0 ∧ ∃ a : w779333 A.dim A.dim, w270328 s.X.Ω s.X.Ω a ∧ ∀ b, push f (s.π b) = s.π (a b) := by
  have := s.w086941
  obtain ⟨add, -, -, N, hN⟩ := w051849 K A m c s f hf
  have z : push f 0 = 0 := left_eq_add.1 ((congrArg (push f) (add_zero 0)).symm.trans (add 0 0))
  have u : ∀ b, (w443008 s.X.Ω (v382633 b), s.π b) ∈ s.u := fun b => (s.emb.w779923.2 _ _).2 (s.w464246 b).symm
  obtain ⟨n, n0, hn⟩ := s.un.w774495.ker.2
  obtain ⟨a, ha⟩ := w922584.v343061 s.emb.tr.sg N n0 fun b o x e => by
    have := hN _ _ (u (n • b))
    rw [hn b o, z, ← e] at this
    exact w922584.v642264 (s.emb.tr.ker.1 ((s.emb.w779923.1 x).1 ((s.emb.base.ker.1 _).1 this)))
  refine ⟨z, a, ⟨N, ha⟩, fun b => sub_eq_zero.1 (s.emb.base.ker.2 _ ?_)⟩
  have := sub_mem (hN _ _ (u b)) (u (a b))
  rwa [Prod.mk_sub_mk, ha, sub_self] at this

theorem w922584.w381272 {g : ℕ} {L : AddSubgroup (w811617 (Fin g))} {φ : Fin 8 → w779333 (8 * g) g} (h : w439130.w611278.Dual.w801044 L φ) {b : w811617 (Fin (8 * g))} {a : w811617 (Fin g)}
    (k : ∀ q, φ q b = (Pi.single 4 a : Fin 8 → w811617 (Fin g)) q) (m : b ∈ w829584 _) : a ∈ L := by
  obtain ⟨t, ht⟩ := h
  have := ((ht b).1 m 0).2
  have z : ∀ j : Fin 4, φ (j.castAdd 4) b = 0 := fun j => (k _).trans (Pi.single_eq_of_ne (M := fun _ : Fin 8 => w811617 (Fin g)) (i := 4) (i' := j.castAdd 4) (Fin.ne_of_val_ne j.2.ne) a)
  have w : φ (Fin.natAdd 4 (0 : Fin 4)) b = a := (k 4).trans (by rw [Pi.single_eq_same])
  simpa only [z, w, smul_zero, Finset.sum_const_zero, sub_zero] using this
theorem w922584.v537254 {g h : ℕ} {G : Type} [AddCommGroup G] {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} (o : w421579 Ω) (o' : w421579 W) {φ : Fin 8 → w779333 h g} {l : ℕ}
    (iso : v463352 W Ω φ l) (on : ∀ x : Fin 8 → w811617 (Fin g), ∃ a, ∀ i, φ i a = x i) {π : w811617 (Fin g) →+ G} (low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ w829584 (Fin h))
    (up : ∀ a ∈ w829584 (Fin h), ∀ i, π (l • φ i a) = 0) : ∃ ψ : Fin 8 → w779333 g h, (∀ i k a, φ k (ψ i a) = (Pi.single i a : Fin 8 → w811617 (Fin g)) k) ∧
      (∀ i, (w270328 Ω W (ψ i) ∧ ∀ a, π a = 0 → ψ i a ∈ w829584 (Fin h)) ∧ w179820 Ω W 1 (ψ i)) ∧ (∀ b, b = ∑ i, ψ i (φ i b)) ∧ (∀ C y, w179820 W W C y → w179820 Ω W C (y ∘ₗ ψ 4)) ∧
      ∀ i (a : w779333 g g), w270328 Ω Ω a → (∀ b, π b = 0 → π (a b) = 0) → ∃ y : w779333 h h, w270328 W W y ∧ (∀ b ∈ w829584 (Fin h), y b ∈ w829584 (Fin h)) ∧ y ∘ₗ ψ 4 = l • (ψ i ∘ₗ a) := by
  obtain ⟨ψ, k, w942729, li⟩ := w922584.v308409 o o' iso on
  have la : ∀ i a, π a = 0 → ψ i a ∈ w829584 (Fin h) := fun i a z => low _ fun q => by
    rw [k]
    obtain rfl | n := eq_or_ne q i
    · rwa [Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne n, map_zero]
  refine ⟨ψ, k, fun i => ⟨⟨(li i).1, la i⟩, ?_⟩, w942729, fun C y => w922584.w750059 o o' (li 4).1 (li 4).2, fun i a p e =>
    ⟨ψ i ∘ₗ a ∘ₗ (l • φ 4), w922584.w451849 o o' l (li i).1 p (iso.lin 4), fun b q => la i (a (l • φ 4 b)) (e _ (up b q 4)), LinearMap.ext fun b => ?_⟩⟩
  · have := w922584.w750059 o o' (li i).1 (li i).2 (w922584.v122109 o')
    rwa [LinearMap.id_comp] at this
  · simp only [LinearMap.comp_apply, LinearMap.smul_apply, k, Pi.single_eq_same, map_nsmul]

theorem w648953 (w051849 : w249175.w826379) : w249175.w878822 := by
  intro K _ A m c s
  have := s.w086941
  obtain ⟨ψ, k, h1, h2, h3, h4⟩ := w922584.v537254 s.emb.tr.sg s.un.sg s.un.iso s.un.w069986 s.un.low s.un.up
  refine ⟨ψ, h1, h2, fun a q => AddMonoidHom.mem_ker.1 (w922584.w381272 s.w381272 (fun r => k 4 r a) q), h3, fun f i hf => ?_⟩
  obtain ⟨z, a, l, e⟩ := w922584.v957874 w051849 s f hf
  obtain ⟨y, hy⟩ := h4 i a l fun b q => (e b).symm.trans ((congrArg (push f) q).trans z)
  exact ⟨a, y, l, e, hy⟩
end w249175.P
