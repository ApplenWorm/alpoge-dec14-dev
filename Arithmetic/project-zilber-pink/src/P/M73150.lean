import P.M26790

set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w570399
open Matrix w380013 w380013.w559729
open w692049 (w555103)
open Lie (v298013)
open w476069 (G w681938 w753623)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : w427199 n A}
variable {φ : A →+* A} {u : w427199 n A}

open Classical in
def v187697 (H : w555103 n l) (Λ : w476069.v574918 l) (g : w427199 n A) : w427199 n A := of fun i j => if H.wt i - H.wt j ∈ Λ then 0 else g i j
theorem w741378 : v187697 H Λ g = 0 ↔ g ∈ w681938 H A Λ := by
  classical exact Matrix.ext_iff.symm.trans (forall₂_congr fun _ _ => ite_eq_left_iff)
theorem w430367 (f : A →+* B) : v187697 H Λ (g.map f) = (v187697 H Λ g).map f := Matrix.ext fun _ _ => by simp [v187697, apply_ite f]
theorem w818388 (f : A →+* B) (i : Fin n) : (Pi.single i 1 : w295602 n B) = f ∘ Pi.single i 1 := funext fun j => by
  simp [Pi.single_apply]
def v663444 (H : w555103 n l) (Λ : w476069.v574918 l) (A : Type) [CommRing A] (g : w427199 n A) : Option (Option (Fin n)) → w427199 n A
  | none => v187697 H Λ g
  | some none => gᵀ * w825663 H.L A * g - w825663 H.L A
  | some (some i) => g * ad H.L A (Pi.single i 1) - ad H.L A (g *ᵥ Pi.single i 1) * g
theorem w149166 (f : A →+* B) (s) : v663444 H Λ B (g.map f) s = (v663444 H Λ A g s).map f := by
  rcases s with _ | _ | i
  · exact w430367 f
  · rw [v663444, v663444, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, w367697, transpose_map]
  · rw [v663444, v663444, Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, w818388 f, w045393, w600122, w600122]
theorem w742278 (γ : w753623 H A) : (∀ s, v663444 H Λ A g s = 0) ↔ w231902 H Λ g := by
  refine ⟨fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 ?_, w476069.w033987 fun i => sub_eq_zero.1 (h (some (some i)))⟩,
    w601614.1 (w741378.1 (h none))⟩, fun a s => ?_⟩
  · have := γ.w825663
    rw [← sub_eq_zero.1 (h (some none)), det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  rcases s with _ | _ | i
  exacts [w741378.2 (w601614.2 a.2), sub_eq_zero.2 (L.w954675.w825663 a.1.2 (mul_nonsing_inv _ (w433939 a))), sub_eq_zero.2 (a.1.2 _)]
def w121947 (H : w555103 n l) (Λ : w476069.v574918 l) (A : Type) [CommRing A] (g : w427199 n A) : Option (Fin n) → w427199 n A
  | none => v187697 H Λ g
  | some i => ad H.L A (g *ᵥ Pi.single i 1) - (g * ad H.L A (Pi.single i 1) - ad H.L A (Pi.single i 1) * g)
theorem w335071 (f : A →+* B) (s) : w121947 H Λ B (g.map f) s = (w121947 H Λ A g s).map f := by
  rcases s with _ | i
  · exact w430367 f
  · rw [w121947, w121947, Matrix.map_sub _ (map_sub f), Matrix.map_sub _ (map_sub f), Matrix.map_mul, Matrix.map_mul, w818388 f, w045393,
      w600122, w600122]
theorem w457521 (s) : w121947 H Λ A (g + g') s = w121947 H Λ A g s + w121947 H Λ A g' s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [w121947, v187697, ite_add_ite]
  · simp only [w121947, add_mulVec, L.w512220]; noncomm_ring
theorem w720223 (π : A) (s) : w121947 H Λ A (π • g) s = π • w121947 H Λ A g s := by
  rcases s with _ | i
  · exact Matrix.ext fun a b => by simp [w121947, v187697]
  · simp only [w121947, smul_mulVec, L.w758509, smul_sub, smul_mul_assoc, mul_smul_comm]
theorem w475183 (γ : w753623 H A) : (∀ s, w121947 H Λ A g s = 0) ↔ ∃ y ∈ w476069.w617979 H A Λ, g = ad H.L A y := by
  refine ⟨fun h => ?_, fun ⟨y, a, e⟩ s => ?_⟩
  · obtain ⟨y, rfl⟩ := γ.tow161820.v668078 fun i => sub_eq_zero.1 (h (some i))
    exact ⟨y, fun _ => γ.tow161820.v928440 (w741378.1 (h none)), rfl⟩
  subst e
  rcases s with _ | i
  exacts [w741378.2 (w476069.w257354 a), sub_eq_zero.2 (L.w343292 _ _)]
theorem v467638 {π : A} (z : π * π = 0) : w231902 H Λ (1 + π • g) ↔ ∀ s, w121947 H Λ A (π • g) s = 0 := by
  have t : ∀ i, ad H.L A ((1 + π • g) *ᵥ Pi.single i 1) * (1 + π • g) - (1 + π • g) * ad H.L A (Pi.single i 1) =
      w121947 H Λ A (π • g) (some i) := fun i => by
    have : ad H.L A ((π • g) *ᵥ Pi.single i 1) * π • g = 0 := by rw [smul_mulVec, L.w758509, smul_mul_smul_comm, z, zero_smul]
    rw [w121947, add_mulVec, one_mulVec, L.w512220, add_mul, mul_add (ad H.L A (_ *ᵥ _)), this]; noncomm_ring
  have o : (1 : w427199 n A) ∈ w681938 H A Λ := w601614.2 w835229.2
  refine ⟨fun a s => ?_, fun h => ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse (B := 1 - π • g) ?_),
    w476069.w033987 fun i => (sub_eq_zero.1 ((t i).trans (h _))).symm⟩, w601614.1 (add_mem o (w741378.1 (h none)))⟩⟩
  · rcases s with _ | i
    exacts [w741378.2 ((Submodule.add_mem_iff_right _ o).1 (w601614.2 a.2)), (t i).symm.trans (sub_eq_zero.2 (a.1.2 _).symm)]
  · rw [mul_sub, mul_one, add_mul, one_mul, smul_mul_smul_comm, z, zero_smul, add_zero, add_sub_cancel_right]
theorem w587595 : w419095 p 0 0 g = g := by simp [w419095]
theorem w796195 : w419095 p k 1 g = 1 + (p : A) ^ k • g := by simp [w419095]
theorem w462542 (P : w590302 p A) : w231902 H Λ ((w419095 p (k + 1) 1 g).map (mk (span {(p : A) ^ (k + 1 + 1)}))) ↔
    ∀ s, w121947 H Λ _ (g.map (mk (w584435 p A))) s = 0 := by
  have e : ∀ j, (p : A ⧸ span {(p : A) ^ (k + 1 + 1)}) ^ j = mk _ ((p : A) ^ j) := fun j => by rw [map_pow, map_natCast]
  rw [w560864, w796195, v467638 (by
    rw [← pow_add, e]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (pow_dvd_pow _ (by omega))))]
  refine forall_congr' fun s => ?_
  rw [w720223, w335071, w335071, e, ← Matrix.ext_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun a b => Ideal.Quotient.eq_zero_iff_mem.trans ((w393896 P.1).trans Ideal.Quotient.eq_zero_iff_mem.symm)
theorem w839619 (ex : w870515) (el : w760503) (hp : p.Prime) (γ : w753623 H A) (P : w590302 p A) (l : Lift p φ) (a : w231902 H Λ u) (o : w686899 p (k + 1) u 1) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : w427199 n B), w433119 p H Λ φ u (k + 1) (k + 1 + 1) i ψ h := by
  obtain ⟨w, rfl⟩ := w087842.1 o
  rw [← w796195] at a ⊢
  have x : ∀ {T : Type} [CommRing T] (y : A →+* T), (p : T) = 0 → ∀ s, w121947 H Λ T (w.map y) s = 0 := fun y z s =>
    (w335071 (g := w.map (mk (w584435 p A))) (Ideal.Quotient.lift _ y (w044465 z y)) s).trans (by
      rw [(w462542 P).1 (w179757 a _), Matrix.map_zero _ (map_zero _)])
  refine rel (c := 1) ex el hp γ P l (w121947 H Λ) (fun _ _ _ _ f _ => w335071 f) (w := w) (one_mul 1) (fun T _ y v z h s => ?_)
    (fun T _ y v => w087842.2 ⟨(p : T) ^ k • (v * w.map y), ?_⟩) (fun T _ v _ => w462542) (fun T _ => by simpa using w655861)
    fun F _ _ f z => ?_
  · rw [w823280, mul_one, w457521, h, x y z, add_zero]
  · rw [w560864]; simp only [w796195, w823280, mul_one, one_mul, mul_add, add_mul, smul_mul_smul_comm]; module
  obtain ⟨y, s, e⟩ := (w475183 (γ.map f)).1 (x f z)
  choose t ht using fun i => w704094 hp (y i)
  refine ⟨_, (w475183 (γ.map f)).2 ⟨t, fun i b => (ht i).2 (s i b), rfl⟩, ?_, by simpa [w796195, z] using one_mem _⟩
  rw [w823280, mul_one, e]
  exact (congrArg (· + _) (w600122 (w124499 hp z) t).symm).trans ((L.w512220 _ _).symm.trans (congrArg _ (funext fun i => (ht i).1)))
def w925012 (H : w555103 n l) (c : ℕ) : Prop := ∀ Λ (p : ℕ) (F : Type) [Field F] [IsAlgClosed F], p.Prime → (p : F) = 0 →
  IsUnit (c.factorial : F) → ∀ g ∈ G H Λ (⊤ : Subring F), ∃ h ∈ G H Λ (⊤ : Subring F), h * g = h.map (· ^ p)
theorem w346712 (h : w476069.w781405) (h' : w476069.w275654) (σ : w476069.Std H) : ∃ c, 0 < c ∧ w313887 H c ∧ w925012 H c := by
  obtain ⟨c, c0, κ⟩ := w794211 h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := w220492 F; have := w450627 F
  obtain ⟨h, b, e⟩ := a Λ F (w124499 hp z) p 1 hp.two_le (v014755 (w414567 (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (w835229 (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
theorem w494780 (ex : w870515) (el : w760503) (hp : p.Prime) (hc : c < p) (κ : w313887 H c) (w384715 : w925012 H c) (P : w590302 p A) (l : Lift p φ)
    (a : w231902 H (w476069.w095070 ⊤ μ) u) (o : w060560 H u) (k : ℕ) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : w427199 n B), w433119 p H (w476069.w095070 ⊤ μ) φ u 0 (k + 1) i ψ h := by
  have v := w858303 hp hc (v511422 P)
  have γ := (κ.w858857 A v).1
  induction k with
  | zero =>
    refine rel (c := 0) ex el hp γ P l (v663444 H (w476069.w095070 ⊤ μ)) (fun _ _ _ _ f _ => w149166 f) (w := 0) (mul_nonsing_inv _ (w433939 a))
      (fun T _ y x _ h => ?_) (fun T _ y x => ?_) (fun T _ x γ _ => ?_) (fun T _ => w305214) fun F _ _ f z => ?_
    · rw [Matrix.map_zero _ (map_zero y), add_zero]
      exact (w742278 (γ.map y)).2 (w939312 ((w742278 (γ.map y)).1 h) (w179757 a y))
    · rw [Matrix.map_zero _ (map_zero y), add_zero, w587595, w587595]; exact w655861
    · rw [w587595, zero_add, pow_one, w742278 (γ.map (mk _))]
    have δ := κ.w858857 F (w569781 v f)
    obtain ⟨h, b, e⟩ := w384715 _ p F hp z (w569781 v f) _ (w790433 δ.1.tow161820 (w499190 δ.1 δ.2 (o.2 F f) (w179757 a f)))
    exact ⟨h, (w742278 δ.1).2 (w157545 δ.1.tow161820 b), by
      rw [Matrix.map_zero _ (map_zero f), add_zero, ← e, nonsing_inv_mul_cancel_right _ _ (w433939 (w179757 a f))],
      by rw [w587595]; exact w476069.w359530 le_top b⟩
  | succ k ih =>
    obtain ⟨B, _, i, ψ, h, b⟩ := ih
    have e := nonsing_inv_mul_cancel_right h (h.map ψ * u.map i) (w433939 b.aut)
    obtain ⟨B', _, i', ψ', h', b'⟩ := w839619 ex el hp (γ.map i) b.pad b.w384715 (w939312 (w939312 (w179757 b.aut ψ) (w179757 a i)) (w860305 b.aut))
      (w102750 (w433939 b.aut) (by rw [e, one_mul]; exact b.eq))
    exact ⟨B', _, _, _, _, b.comp el hp b' e⟩

theorem w786445 (h : w476069.w781405) (h' : w476069.w275654) (ex : w870515) (el : w760503) : w838790 := fun _ _ _ σ => let ⟨c, c0, κ, w384715⟩ := w346712 h h' σ
  ⟨c, c0, fun _ p _ hp hc _ A _ φ u k P l a o => by
    rcases k with _ | k
    · exact ⟨A, _, .id A, φ, 1, P, w748126, .id A, fun Q q _ => ⟨Q, q, Q.comap_id⟩, l, rfl, w835229, w305214,
        fun _ _ _ y _ _ _ _ _ _ => ⟨y, ⟨rfl, w305214⟩, fun _ z => z.1⟩⟩
    obtain ⟨B, _, i, ψ, h, b⟩ := w494780 ex el hp hc κ w384715 P l a o k
    refine ⟨B, _, i, ψ, h, b.pad, b.w368920, b.fin, fun Q q m => ?_, b.w384715, b.w067924, b.aut, b.eq,
      fun T _ χ y ε P l c a => b.un T χ y ε P l c a w305214⟩
    obtain ⟨F, _, _, f, rfl⟩ := w809121 Q q
    obtain ⟨f, rfl, -⟩ := b.w020667 F f ((map_natCast f p).symm.trans m)
    exact ⟨_, RingHom.ker_isPrime f, rfl⟩⟩

end w581521.w556393.w570399
