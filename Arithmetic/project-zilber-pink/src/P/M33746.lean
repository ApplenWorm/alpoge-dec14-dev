import P.M13361

set_option autoImplicit false
noncomputable section
namespace w837530.B
open Matrix Module w581521 w581521.L w175273 w175273.L
variable {j : ℕ}

section
variable {K X Y V : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup V] [Module K V]
def w753228 (N : Fin j → Submodule K V) (U : Submodule K V) : Submodule K (Fin j → V) where
  carrier := {a | ∀ i, a i ∈ N i ∧ ∀ k, a i - a k ∈ U}
  zero_mem' i := ⟨zero_mem _, fun _ => (sub_self (0 : V)).symm ▸ zero_mem _⟩
  add_mem' a b i := ⟨add_mem (a i).1 (b i).1, fun k => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]; exact add_mem ((a i).2 k) ((b i).2 k)⟩
  smul_mem' c _ a i := ⟨(N i).smul_mem c (a i).1, fun k => by
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub]; exact U.smul_mem c ((a i).2 k)⟩
variable [FiniteDimensional K X]
theorem w057762 (U : Submodule K X) (f : X →ₗ[K] Y) : finrank K (U.map f) + finrank K ↥(U ⊓ LinearMap.ker f) = finrank K U := by
  rw [← LinearMap.finrank_range_add_finrank_ker (f.domRestrict U), LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq U, Submodule.map_comap_subtype]
theorem w745255 [FiniteDimensional K V] (S : Submodule K X) (f : X →ₗ[K] Y) (π : Fin j → X →ₗ[K] V) (N : Fin j → Submodule K V)
    (h0 : ∀ a, (∀ i, π i a = 0) → f a = 0) (h : ∀ k, ∀ a ∈ S, π k a = 0 → ∀ i, π i a ∈ N i) :
    finrank K (S.map f) ≤ finrank K V + ∑ i, finrank K (N i) := by
  obtain ⟨p, hp⟩ : ∃ p : X →ₗ[K] V, ∀ a ∈ S, p a = 0 → ∀ i, π i a ∈ N i := by
    cases j
    exacts [⟨0, fun _ _ _ i => i.elim0⟩, ⟨π 0, h 0⟩]
  have e1 := w057762 S f
  have e2 := w057762 S p
  have w694113 := w057762 (S ⊓ LinearMap.ker p) (LinearMap.pi π)
  have w033666 := (S.map p).finrank_le
  have w574061 := Submodule.finrank_mono (show S ⊓ LinearMap.ker p ⊓ LinearMap.ker (LinearMap.pi π) ≤ S ⊓ LinearMap.ker f from
    fun a u => ⟨u.1.1, h0 a (congrFun u.2)⟩)
  let ι : (∀ i, N i) →ₗ[K] (Fin j → V) := LinearMap.pi fun i => (N i).subtype ∘ₗ LinearMap.proj i
  have w727708 := (Submodule.finrank_mono (show (S ⊓ LinearMap.ker p).map (LinearMap.pi π) ≤ LinearMap.range ι by
    rintro _ ⟨a, u, rfl⟩
    exact ⟨fun i => ⟨_, hp a u.1 u.2 i⟩, rfl⟩)).trans ι.finrank_range_le
  rw [finrank_pi_fintype] at w727708
  omega
end

variable {E F : w063846} {q : (Fin j → w295602 E.n ℚ) →ₗ[ℚ] w295602 F.n ℚ} {t : (Fin j → w295602 E.n ℝ) →ₗ[ℝ] w295602 F.n ℝ} {y : Fin j → w295602 E.n ℝ}
theorem w216438 {R : Type} [CommRing R] (y : Fin j → w295602 E.n R) (i : Fin j) (b : w295602 E.n R) :
    (fun k => ad E.L R (y k) *ᵥ (Pi.single i b : Fin j → _) k) = Pi.single i (ad E.L R (y i) *ᵥ b) := funext fun k => by
  rcases eq_or_ne k i with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, mulVec_zero]
theorem w863841 {U : w508236 E.n} {y : w295602 E.n ℝ} (h : E.w496948 U y) : ∀ a ∈ E.v804134 y, ∀ u ∈ U, ad E.L ℚ a *ᵥ u ∈ U := by
  let N : w508236 E.n :=
    { carrier := {x | ∀ u ∈ U, ad E.L ℚ x *ᵥ u ∈ U}
      add_mem' := fun a b u v => by rw [w512220, add_mulVec]; exact add_mem (a u v) (b u v)
      zero_mem' := fun u _ => by rw [w611040, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a u v => by rw [w758509, smul_mulVec]; exact U.smul_mem c (a u v) }
  refine show E.v804134 y ≤ N from sInf_le ⟨fun x a x' b u v => ?_, w990276.2 fun φ u v => w194913 φ y u ▸ w990276.1 (h.2.2 u v) φ⟩
  rw [eq_sub_of_add_eq (v511422 x x' u).symm]
  exact sub_mem (a _ (b u v)) (b _ (a u v))
variable (q t) in
structure w156585 : Prop where
  inj : Function.Injective t
  w810407 : ∀ a b, ad F.L ℚ (q a) *ᵥ q b = q fun i => ad E.L ℚ (a i) *ᵥ b i
  w059037 : ∀ a b, ad F.L ℝ (t a) *ᵥ t b = t fun i => ad E.L ℝ (a i) *ᵥ b i
  phi : ∀ (φ : ℝ →ₗ[ℚ] ℚ) a, φ ∘ t a = q fun i => φ ∘ a i
  w729349 : ∀ a, w729349 (q a) = t fun i => w729349 (a i)
variable (h : w156585 q t)
include h
theorem w156585.v892529 {U : w508236 F.n} (o : F.w496948 U (t y)) {i} (m : y i ∈ E.X) :
    ∃ k, E.w496948 k (y i) ∧ ∀ w, w ∈ w398963 k ↔ t (Pi.single i w) ∈ w398963 U := by
  have e : ∀ w, w ∈ w398963 (U.comap (q ∘ₗ LinearMap.single ℚ (fun _ => w295602 E.n ℚ) i)) ↔ t (Pi.single i w) ∈ w398963 U := fun w => by
    rw [w990276, w990276]
    refine forall_congr' fun φ => ?_
    rw [h.phi, show (fun k => φ ∘ (Pi.single i w : Fin j → _) k) = Pi.single i (φ ∘ w) from
      funext (Pi.apply_single (fun _ (v : w295602 E.n ℝ) => φ ∘ v) (fun _ => funext fun _ => φ.map_zero) i w)]
    rfl
  refine ⟨_, ⟨m, fun a u b v => ?_, fun a u => (e _).2 ?_⟩, e⟩
  · have := o.2.1 (q (Pi.single i a)) u (q (Pi.single i b)) v
    rwa [h.w810407, w216438, Pi.single_eq_same] at this
  · rw [← w216438, ← h.w059037]
    exact w922871 o.2.2 _ ((e _).1 (w663332 u))
theorem w156585.up {U : w508236 E.n} (o : ∀ i, E.w496948 U (y i)) (d : ∀ i k, y i - y k ∈ w398963 U) (m : t y ∈ F.X) :
    F.sd (t y) ≤ E.n + ∑ i, E.w457948 (U ⊓ E.v804134 (y i)) (y i) := by
  have a := fun i => w958473 (o i).1
  have w456038 : F.v804134 (t y) ≤ (w753228 (fun i => E.v804134 (y i)) U).map q := sInf_le ⟨by
    rintro _ ⟨b, u, rfl⟩ _ ⟨c, v, rfl⟩
    refine ⟨_, fun i => ⟨(a i).2.1 _ (u i).1 _ (v i).1, fun k => ?_⟩, (h.w810407 b c).symm⟩
    have := sub_mem (w863841 (o k) _ (u k).1 _ ((v i).2 k)) (w863841 (o i) _ (v i).1 _ ((u i).2 k))
    rwa [w605519 (c i), w550753, sub_mulVec, mulVec_sub, sub_neg_eq_add, add_comm, sub_add_sub_cancel] at this,
    w990276.2 fun φ => ⟨_, fun i => ⟨w990276.1 (a i).2.2 φ, fun k => by
      convert w990276.1 (d i k) φ using 1
      exact funext fun _ => (φ.map_sub _ _).symm⟩, (h.phi φ y).symm⟩⟩
  have w475049 : w398963 (F.v804134 (t y)) ≤ (w753228 (fun i => w398963 (E.v804134 (y i))) (w398963 U)).map t := w934931.2 fun z u => by
    obtain ⟨b, v, rfl⟩ := w456038 u
    refine ⟨_, fun i => ⟨w663332 (v i).1, fun k => ?_⟩, (h.w729349 b).symm⟩
    convert w663332 ((v i).2 k) using 1
    exact funext fun _ => (Rat.cast_sub _ _).symm
  have := w745255 ((w398963 (F.v804134 (t y)) ⊓ F.pp (t y)).comap t) t (fun i => LinearMap.proj i)
    (fun i => w398963 (U ⊓ E.v804134 (y i)) ⊓ E.pp (y i)) (fun b u => (congrArg t (funext u)).trans t.map_zero) fun k b u z i => by
      obtain ⟨c, v, e⟩ := w475049 u.1
      obtain rfl := h.inj e
      have s := w769347 m u.2
      rw [h.w059037, h.w059037, ← map_neg] at s
      refine ⟨w442435.ge ⟨?_, (v i).1⟩, -(ad E.L ℝ (y i) *ᵥ c i), ?_⟩
      · have w := (v i).2 k
        rwa [show c k = 0 from z, sub_zero] at w
      · rw [mulVecLin_apply, mulVec_neg]
        exact neg_eq_iff_eq_neg.2 (congrFun (h.inj s) i)
  rw [Submodule.map_comap_eq_of_le (inf_le_left.trans (w475049.trans (LinearMap.map_le_range))), finrank_fin_fun,
    w396689 (w115923 (w958473 m)), Finset.sum_congr rfl fun i _ => w396689 (w733777 (o i) (w115923 (a i))), ← Finset.mul_sum] at this
  rw [w063846.sd]
  omega
omit h
open w892357 in
theorem w525201 {g r : ℕ} {B : w892357 g} (a : w481439) (d : w262357) (y : w037870) {l : B.L r} {x : B.P r} {𝔲} (s : w228282.w642562.w886607 𝔲) (h : w496948 l x) :
    B.E.w457948 (w384715 l ⊓ B.E.v804134 (B.v687841 x)) (B.v687841 x) ≤ B.E.w457948 (w384715 (l ⊓ w240665 𝔲 x)) (B.v687841 x) := by
  have m : w496948 (w240665 𝔲 x) x := ⟨(w676723 a s h.1.1).w831843 a.l, w115923 (w958473 h.2.1)⟩
  obtain ⟨n, e⟩ := w718281 a h m
  obtain ⟨g1, g2, -⟩ := w997254 a d n
  refine ((y.w497427 _ _ _ (w733777 (w997254 a d h).1 m.2)).2.1 _ g1 fun v u => ?_).1
  obtain ⟨v, v', rfl⟩ := w738141 B.e v
  have w := ((B.w938532.2.1 _ _).1 u.1).1
  obtain ⟨T, rfl, k⟩ := w167814 a d h.1.1 w
  have c := (w578466 B.w938532).v804134 (y := B.v687841 x) (w775123 (x := x) ▸ w760036 h.1.1)
  rw [w775123, ← w675808 a d s h.1.1] at c
  obtain ⟨u1, w780697⟩ := w442435.le u.2
  have w247127 := w954870.1 (w442435.le u1).2
  have w187560 := w954870.1 (w156905.2 c w780697)
  rw [Pi.sub_comp, w775123, w578995] at w247127 w187560
  exact g2 (T, v') (e.ge ⟨⟨k _ h.1 ⟨w, w247127⟩, u.1, (w442435.le u1).1⟩, k _ m.1 ⟨w, w187560⟩, u.1, w780697⟩)
end w837530.B
