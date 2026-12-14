import P.M95955
import P.M75138
import P.M58596

set_option autoImplicit false
noncomputable section
namespace w581521.v405338
open Matrix Set w581521.v568754
open v805736.w446365 (w844588 w253824 v893965)
open w810138.F (w357546 w937705 w755641)

structure w579524 : Prop where
  n1 : w810138.F.w966260
  w456038 : w810138.F.v575289
  w475049 : w810138.F.v952115
  w595371 : w810138.F.w738794
  w303567 : w810138.F.w513889
  p2 : w810138.F.w260135
  w042049 : w810138.F.w645496
  w182631 : w810138.F.w239012
  w734003 : w810138.F.w881752
  tr : w810138.F.w975152
  w109143 : w810138.F.w781405
  a2 : w810138.F.w410957
  lv : F.w249175
  w924829 : F.w311857
  w497427 : F.w973823
  w485162 : F.w814132
  w811016 : F.w753698
  w599009 : F.w997614
  w059456 : F.w406020
  t0 : F.w321718
  ch : N.w722121
  w925231 : w006228
  al : w655437
  w959335 : w288750
  re : w883958
  w222901 : w112019
  spec : w701412
  w899098 : w950072
  ho : w444342
  w603763 : w812411
  fr : w640954
  w357546 : w846000
  sp : w865545
  nu : w181703
  w824638 : w234091.w232284
  w942729 : w234091.w481345
  w883369 : w234091.w792789

section
variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)} {w060384 : Set A → Prop} {V W S : Set A} (n1 : w810138.F.w966260) (n : w937705 X 𝓕)
theorem w199134 (s : w060384 S) (l : W ⊆ S) : w810138.F.w316019 X 𝓕 w060384 W ≤ w810138.F.dim X 𝓕 S - w810138.F.dim X 𝓕 W :=
  sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (Exists.intro S ⟨s, l, rfl⟩))) _
include n1 n
theorem w986837 (l : W ⊆ V) : w810138.F.dim X 𝓕 W ≤ w810138.F.dim X 𝓕 V := (n1 _ _ _ n).2.2.2.1 _ _ l
theorem w265577 (a : w810138.F.w989219 X 𝓕 W) (b : w810138.F.w989219 X 𝓕 V) (l : W ⊆ V) (d : w810138.F.dim X 𝓕 V ≤ w810138.F.dim X 𝓕 W) :
    W = V := by_contra fun z => d.not_gt (((n1 _ _ _ n).2.2.2.2 W a).2 V b (l.ssubset_of_ne z))
theorem w873941 (h : IsLeast {S | w060384 S ∧ W ⊆ S} S) : w810138.F.w316019 X 𝓕 w060384 W = w810138.F.dim X 𝓕 S - w810138.F.dim X 𝓕 W :=
  congrArg (fun m : ℕ => (m : ℤ) - _) (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, fun _ ⟨_, a, b, e⟩ => e ▸ w986837 n1 n (h.2 ⟨a, b⟩)⟩)
theorem w920557 (w : w810138.F.w989219 X 𝓕 W) (l : W ⊆ V) :
    ∃ Y, w810138.F.w061664 X 𝓕 w060384 V Y ∧ W ⊆ Y ∧ w810138.F.w316019 X 𝓕 w060384 Y ≤ w810138.F.w316019 X 𝓕 w060384 W := by
  obtain ⟨Y, ⟨a, b, c, d⟩, e⟩ := Nat.sSup_mem (s := w810138.F.dim X 𝓕 '' {Y | w810138.F.w989219 X 𝓕 Y ∧ Y ⊆ V ∧ W ⊆ Y ∧
    w810138.F.w316019 X 𝓕 w060384 Y ≤ w810138.F.w316019 X 𝓕 w060384 W}) ⟨_, W, ⟨w, l, subset_rfl, le_rfl⟩, rfl⟩
    ⟨_, forall_mem_image.2 fun Y y => w986837 n1 n y.2.1⟩
  refine ⟨Y, ⟨a, b, fun Z z u v => d.trans_lt (not_le.1 fun t => ?_)⟩, c, d⟩
  exact (((n1 _ _ _ n).2.2.2.2 Y a).2 Z z u).not_ge (e ▸ le_csSup ⟨_, forall_mem_image.2 fun Y y => w986837 n1 n y.2.1⟩
    ⟨Z, ⟨z, v, c.trans u.1, t⟩, rfl⟩)
theorem v187697 (v : w810138.F.w989219 X 𝓕 V) (f : {W | w810138.F.w061664 X 𝓕 w060384 V W}.Finite) : ∃ Z, w810138.F.v556251 X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ W, w810138.F.w989219 X 𝓕 W → W ⊆ V → ¬ W ⊆ Z → w810138.F.w316019 X 𝓕 w060384 V ≤ w810138.F.w316019 X 𝓕 w060384 W := by
  obtain ⟨a, b⟩ := (n1 _ _ _ n).2.2.1 _ (f.inter_of_left {W | W ≠ V}) fun _ u => u.1.1.1
  refine ⟨_, a, fun u => ?_, fun W w l z => ?_⟩
  · obtain ⟨Y, y, u⟩ := b V v u
    exact y.2 (y.1.2.1.antisymm u)
  · obtain ⟨Y, y, c, d⟩ := w920557 n1 n (w060384 := w060384) w l
    exact (by_contra fun t => z (subset_sUnion_of_subset _ _ c ⟨y, t⟩) : Y = V) ▸ d
end

structure v080436 (D : w063846) (Γ : Subgroup (w473129 D.n)) (𝓕 : Set (w295602 D.n ℝ → ℂ)) : Prop where
  ar : v724242 D.L D.y₀ Γ
  g1 : Γ ≤ D.w499190 1
  e : v556251 D.L D.y₀ Γ = w810138.F.v556251 D.X 𝓕
  cl : ∀ W, w810138.F.v556251 D.X 𝓕 W ↔ w810138.F.v556251 D.X D.w414667 W ∧ w059429 Γ W = W
  n : w937705 D.X 𝓕
  gen : v893965 D.X 𝓕
  w384715 : ∀ U y, D.w496948 U y → w810138.F.w989219 D.X 𝓕 (w059429 Γ (D.v460018 U y)) ∧ w810138.F.dim D.X 𝓕 (w059429 Γ (D.v460018 U y)) = D.w457948 U y

variable {D : w063846} {Γ : Subgroup (w473129 D.n)} {𝓕 𝓕' : Set (w295602 D.n ℝ → ℂ)} {V W S : Set (w295602 D.n ℝ)} {p : w295602 D.n ℝ} {U : w508236 D.n}
theorem v080436.congr (h : v080436 D Γ 𝓕) (c : ∀ W, w810138.F.v556251 D.X 𝓕' W ↔ w810138.F.v556251 D.X D.w414667 W ∧ w059429 Γ W = W) : v080436 D Γ 𝓕' := by
  have e : w810138.F.v556251 D.X 𝓕 = w810138.F.v556251 D.X 𝓕' := funext fun W => propext ((h.cl W).trans (c W).symm)
  obtain ⟨a, b, d, -, ⟨n1, w570428, w074350, w809400⟩, g, l⟩ := h
  unfold w810138.F.v043199 w810138.F.w989219 at w809400
  unfold v893965 w810138.F.w989219 at g
  unfold w810138.F.dim w810138.F.v043199 w810138.F.w989219 at l
  rw [e] at d n1 w570428 w074350 w809400 g l
  exact ⟨a, b, d, c, ⟨n1, w570428, w074350, w809400⟩, g, l⟩
theorem w441847 (v : w579524) (ar : v724242 D.L D.y₀ Γ) : v080436 D Γ (w296653 D Γ) := by
  obtain ⟨r, θ, 𝒯, B⟩ := v.w925231 D 3 three_pos dvd_rfl
  obtain ⟨Λ, g1, w166225, le, w414664, nm, c, c', n0, n, gen, sp, e⟩ := w537204 v.n1 v.w595371 v.p2 v.lv v.w959335 v.w899098 v.ho v.w603763 v.w357546 v.sp B ar
  refine ⟨ar, g1, e, (v.w603763 D Γ g1).2.1, ⟨(c'.cl _).2 ⟨n.empty, v805736.w446365.w284742⟩, fun Y Z y z => (c'.cl _).2
    ⟨n.union _ _ ((c'.cl _).1 y).1 ((c'.cl _).1 z).1, by rw [v805736.w446365.w133520, ((c'.cl _).1 y).2, ((c'.cl _).1 z).2]⟩,
    fun 𝒞 a b => n.wf 𝒞 a fun Y y => ((c'.cl _).1 (b Y y)).1, ?_⟩, fun V w 𝒵 a b u => ?_, fun U y u => ?_⟩
  · rw [v805736.w446365.w221617 c'.cl v.n1 n c'.act c'.w590779 (v805736.w446365.w212374 c'.act subset_rfl)]
    exact n.bdd
  · obtain ⟨Y, y, rfl⟩ := v805736.w446365.w338638 c'.cl v.n1 n c'.act c'.w590779 w
    obtain ⟨Z, z, l⟩ := gen Y y 𝒵 a (fun Z z => ((c'.cl _).1 (b Z z)).1)
      ((v805736.w446365.w997941 c'.act (w253824 y.1)).trans u)
    exact ⟨Z, z, (v805736.w446365.w081381 l).trans ((c'.cl _).1 (b Z z)).2.le⟩
  · have a := c'.v121055 (sp U y u)
    have b := v805736.w446365.w152397 c'.cl v.n1 n c'.act c'.w590779 (sp U y u)
    rw [← v805736.w446365.w152397 c.cl v.n1 n c.act c.w590779 (sp U y u), w415444, w415444, w573963 le, w573963 w414664,
      (v.al D 3 _ θ 𝒯 three_pos dvd_rfl B U y u).2] at b
    rw [w415444, w573963 le] at a
    exact ⟨a, b⟩
theorem w365333 (lv : F.w249175) (f : w049370 D 1 Γ) : v724242 D.L D.y₀ Γ := by
  have := f.2
  refine ⟨fun _ g => v905798 lv (f.1 g), _, finite_range fun a : D.w499190 1 ⧸ Γ.subgroupOf (D.w499190 1) => a.out.1, fun γ g => ?_⟩
  obtain ⟨ρ, e⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.w499190 1)) ⟨γ, w648609 lv g⟩
  exact ⟨_, ⟨_, congrArg Subtype.val e⟩, by simpa using Γ.inv_mem ρ.2⟩
theorem w043570 (v : w579524) {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) : v080436 D (D.w499190 3) (w357546 θ) :=
  (w441847 v (w365333 v.lv ((v.w899098 D).1 3 three_pos))).congr (v.w959335 D 3 _ θ 𝒯 three_pos dvd_rfl B)

instance : Countable (w508236 D.n) := Function.Surjective.countable
  (f := fun s : Finset (w295602 D.n ℚ) => Submodule.span ℚ (s : Set (w295602 D.n ℚ))) fun U => IsNoetherian.noetherian U
theorem w253176 (l : W ⊆ V) : w059429 Γ W ⊆ w059429 Γ V := fun _ ⟨γ, g, x, u, e⟩ => ⟨γ, g, x, l u, e⟩
theorem w471515 {γ} (g : γ ∈ Γ) (W : Set (w295602 D.n ℝ)) : w059429 Γ (v089970 γ '' W) = w059429 Γ W := Subset.antisymm
  (by rintro _ ⟨δ, d, _, ⟨x, u, rfl⟩, rfl⟩; exact ⟨_, mul_mem d g, x, u, (w963817 _ _ x).symm⟩)
  (by rintro _ ⟨δ, d, x, u, rfl⟩; exact ⟨_, mul_mem d (inv_mem g), _, ⟨x, u, rfl⟩, by rw [w963817, w303234]⟩)
theorem w058938 {n : ℕ} : w398963 (⊥ : w508236 n) = ⊥ := eq_bot_iff.2 (L.w934931.2 fun x u => by
  rw [(Submodule.mem_bot ℚ).1 u]; exact funext fun _ => Rat.cast_zero)
theorem w536226 (u : p ∈ D.X) : D.w496948 ⊥ p ∧ D.v460018 ⊥ p = {p} ∧ D.w457948 ⊥ p = 0 :=
  ⟨⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl, fun x v => by
    rw [(Submodule.mem_bot ℝ).1 (w058938.le (L.w663332 v)), mulVec_zero]; exact zero_mem _⟩,
  Set.ext fun x => ⟨fun a => sub_eq_zero.1 (w058938.le a.2), fun a => by rw [show x = p from a]; exact ⟨u, by simp⟩⟩,
  by rw [w063846.w457948, w058938, bot_inf_eq, finrank_bot]⟩
theorem w914503 {U' : w508236 D.n} (l : U ≤ U') : D.w457948 U p ≤ D.w457948 U' p :=
  Nat.div_le_div_right (Submodule.finrank_mono (inf_le_inf_right _ (L.w156905.2 l)))
theorem w731507 (h : D.w668408 U p) : D.v804134 p ≤ U := sInf_le h.2
theorem w877735 (h : D.w668408 U p) : w733592 D.L D.y₀ Γ (w059429 Γ (D.v460018 U p)) :=
  ⟨U, h.2.1, ⟨p, h.1, h.2.2⟩, congrArg (w059429 Γ) (w405687 h).2.symm⟩
theorem w057777 : v117186 D.L D.y₀ Γ = fun U y => w059429 Γ (D.v460018 U y) := funext fun _ => funext fun _ => Set.ext fun _ =>
  ⟨fun ⟨γ, g, x, a, b, e⟩ => ⟨γ, g, x, ⟨a, b⟩, e⟩, fun ⟨γ, g, x, a, e⟩ => ⟨γ, g, x, a.1, a.2, e⟩⟩

namespace v080436
variable (h : v080436 D Γ 𝓕)
include h
theorem v308409 (w : w810138.F.v556251 D.X 𝓕 W) {γ} (g : γ ∈ Γ) (u : p ∈ W) : v089970 γ p ∈ W := w341202.1 ((h.cl W).1 w).2 γ g p u
theorem w604837 (w : w810138.F.v556251 D.X 𝓕 W) (l : V ⊆ W) : w059429 Γ V ⊆ W := (w253176 l).trans ((h.cl W).1 w).2.le
theorem v749107 (u : p ∈ D.X) : w810138.F.w989219 D.X 𝓕 (w059429 Γ {p}) ∧ w810138.F.dim D.X 𝓕 (w059429 Γ {p}) = 0 := by
  have := h.w384715 ⊥ p (w536226 u).1
  rwa [(w536226 u).2.1, (w536226 u).2.2] at this
theorem opt (zp : w789668) : w810138.F.w485932 D.X 𝓕 (w733592 D.L D.y₀ Γ) := by
  have := (zp D.n D.L D.y₀ Γ D.mem h.ar).2.1
  unfold w061664 w316019 dim v043199 w989219 at this
  rw [h.e] at this
  exact this
variable (v : w579524)
include v
theorem w002797 (s : w733592 D.L D.y₀ Γ S) (u : p ∈ S) : ∃ U, D.w668408 U p ∧ S = w059429 Γ (D.v460018 U p) := by
  obtain ⟨U, a, -, rfl⟩ := s
  obtain ⟨γ, g, x, t, rfl⟩ := u
  obtain ⟨U', a', e⟩ := w459572 v.lv (h.g1 g) a
  have b : D.w668408 U' (v089970 γ x) := let k := e.le ⟨x, t, rfl⟩; ⟨k.1, a', k.2⟩
  exact ⟨U', b, by rw [← (w405687 b).2, ← e, w471515 g]; rfl⟩
theorem v540313 (u : p ∈ D.X) : IsLeast {S | w733592 D.L D.y₀ Γ S ∧ p ∈ S} (w059429 Γ (D.v460018 (D.v804134 p) p)) :=
  ⟨⟨w877735 (L.w958473 u), w828154 _ _ (w529582 (L.w115923 (L.w958473 u)))⟩, fun _ s =>
    let ⟨_, a, e⟩ := h.w002797 v s.1 s.2; e ▸ w253176 fun _ t => ⟨t.1, L.w156905.2 (w731507 a) t.2⟩⟩
theorem snd : w755641 D.X 𝓕 (w733592 D.L D.y₀ Γ) := v805736.w446365.v540313 h.gen
  ((countable_range fun U => w059429 Γ (v232593 D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm)
  (fun _ s => let ⟨_, _, ⟨_, b⟩, e⟩ := id s; let ⟨U, a, e⟩ := h.w002797 v s (e.ge (w828154 _ _ b)); e ▸ (h.w384715 U _ (L.w115923 a)).1)
  fun _ u => ⟨_, h.v540313 v u⟩
theorem w788870 (s : w733592 D.L D.y₀ Γ S) (u : p ∈ S) : D.sd p ≤ w810138.F.dim D.X 𝓕 S := by
  obtain ⟨U, a, rfl⟩ := h.w002797 v s u
  exact (w914503 (w731507 a)).trans (h.w384715 U p (L.w115923 a)).2.ge
theorem v187697 (zp : w789668) (w : w810138.F.w989219 D.X 𝓕 V) : ∃ Z, w810138.F.v556251 D.X 𝓕 Z ∧ ¬ V ⊆ Z ∧
    ∀ p ∈ V, p ∉ Z → w810138.F.w316019 D.X 𝓕 (w733592 D.L D.y₀ Γ) V ≤ D.sd p := by
  obtain ⟨Z, a, b, c⟩ := v405338.v187697 v.n1 h.n w (h.opt zp V w)
  refine ⟨Z, a, b, fun p u z => ?_⟩
  have x := w253824 w.1 u
  have k := h.w384715 _ p (L.w115923 (L.w958473 x))
  have := (c _ (h.v749107 x).1 (h.w604837 w.1 (singleton_subset_iff.2 u)) fun t => z (t (w828154 _ _ rfl))).trans
    (w199134 (h.v540313 v x).1.1 (h.w604837 k.1.1 (singleton_subset_iff.2 (h.v540313 v x).1.2)))
  rw [k.2, (h.v749107 x).2] at this
  simpa [w063846.sd] using this
end v080436

end w581521.v405338
