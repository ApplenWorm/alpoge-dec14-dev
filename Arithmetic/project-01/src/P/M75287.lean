import P.M94713
import P.M58657

set_option autoImplicit false
namespace w675311
open MvPolynomial w341306 w676888

theorem w676888.v472061 (cr : w199437) {N n a c : ℕ} {A B : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (e : ℕ) (γ : w915440 N n a A) (G : Fin c → v288669 N A)
    (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N) (l l' : Fin N) (S S' : Fin a → Fin (n + 1) → Fin N) :
    map ψ (rel e γ G κ μ l l' S S') = rel e (fun l S => map ψ (γ l S)) (w910061 ψ G) κ μ l l' S S' := by
  have h : ∀ s : Fin (n + 1) → Fin N, map ψ (Matrix.of fun i j => w627130 G κ (μ i) (X (s j))).det =
      (Matrix.of fun i j => w627130 (w910061 ψ G) κ (μ i) (X (s j))).det := fun s => by
    rw [RingHom.map_det]
    refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
    exact ((cr N c A G κ (μ i)).2.2.2.2 B ψ (X (s j))).symm.trans (congrArg _ (map_X ψ (s j)))
  unfold rel
  rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_X, map_X, map_prod, map_prod]
  simp only [h]

theorem w530470 : w519771 → w274341 → w199437 → w820184 → w291412 := by
  intro w537118 gb cr ci N n d a b E J _ _ G₀ ⟨hom, w347583, e, γ₀, can⟩
  have on : ∀ (A J : Type) [CommRing A] [Fintype J] (G : J → v288669 N A) (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k),
      w662836 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0 := fun A J _ _ G k _ φ x => ((gb N A J G).1 k φ x).1
  have w814753 : ∀ (J : Type) [Fintype J] (F : J → v288669 N E) f, w850767 F f → ∀ l, ∃ e : ℕ, (X l * f) ^ e ∈ Ideal.span (Set.range F) :=
    fun J _ F f h => (w537118 N E (gen F)).2.2.2.2.1 f fun k _ φ x o => h k φ x ((on E J F k φ x).1 o)
  suffices h : w820043 E fun A _ ι => ∀ G : J → v288669 N A, w910061 ι G = G₀ → w802996 (N - (n + 1)) G ∧ ∃ e γ, w487496 n a b e (gen G) γ by
    obtain ⟨T, f, h⟩ := h
    exact ⟨T, f, fun A _ ι G i s q => ⟨fun j => IsHomogeneous.of_map i ((congrFun q j).symm ▸ hom j : (w910061 ι G j).IsHomogeneous d), h A ι i s G q⟩⟩
  by_cases le : n + 1 ≤ N
  swap
  · refine (w684590 w814753 (F₀ := G₀) (f₀ := 1) fun k _ φ x o => absurd ?_ le).mono fun A _ ι _ h G q => ?_
    · have o' := (on E J G₀ k φ x).2 o
      obtain ⟨w, c, w247127, w187560, -⟩ := can.2 k φ x o'.1 o'.2
      exact ((((gb N E J G₀).1 k φ x).2 o').2 n w ⟨w247127, w187560⟩).1
    · have z : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), ¬ w662836 (gen G) φ x := fun k _ φ x o =>
        one_ne_zero ((eval₂_one φ x).symm.trans (h G 1 (congrFun q) (map_one _) k φ x ((on A J G k φ x).1 o)))
      exact ⟨fun k _ φ x o => absurd o (z k φ x), 0, fun _ _ => 0, fun _ _ => isHomogeneous_zero _ _ _, fun k _ φ x x0 o => absurd ⟨x0, o⟩ (z k φ x)⟩
  have c := (ci N n a b e E J G₀ γ₀ w347583 le can.1).1 can
  obtain ⟨m, t, ht⟩ := w676888.fin (F := G₀) (H := fun s : {s : (Fin (N - (n + 1)) → J) × (Fin (N - (n + 1)) → Fin N) × v288669 N E //
      ∀ j, s.2.2 * G₀ j ∈ gen (G₀ ∘ s.1)} => s.1.2.2 * v015178 G₀ s.1.1 s.1.2.1) fun k _ φ x o => by
    obtain ⟨ι, κ, h, p, q⟩ := w347583 k φ x ((on E J G₀ k φ x).2 o)
    exact ⟨⟨(ι, κ, h), p⟩, q⟩
  have a1 := w676888.lift fun i => (t i).1.2.2
  have a2 := w676888.lift (Function.uncurry γ₀)
  have a3 := nz w814753 ht
  have w560602 := w820043.all fun i => w820043.all fun j => w946033 ((t i).2 j)
  have w531508 := nz w814753 (F₀ := G₀) (H₀ := Function.uncurry γ₀) fun k _ φ x o => by
    obtain ⟨l, S, q⟩ := (c k φ x ((on E J G₀ k φ x).2 o)).1
    exact ⟨(l, S), q⟩
  have w142267 := w820043.all fun ι : Fin (N - (n + 1)) → J => w820043.all fun κ => w820043.all fun μ => w820043.all fun l => w820043.all fun l' => w820043.all fun S => w820043.all fun S' =>
    w684590 w814753 (F₀ := G₀) (f₀ := rel e γ₀ (G₀ ∘ ι) κ μ l l' S S') fun k _ φ x o => (c k φ x ((on E J G₀ k φ x).2 o)).2 ι κ μ l l' S S'
  refine (a1.v873474 (a2.v873474 (a3.v873474 (w560602.v873474 (w531508.v873474 w142267))))).mono ?_
  rintro A _ ι inj ⟨⟨h, w747348⟩, ⟨γ, w583709⟩, w462446, w810668, w623347, w355749⟩ G rfl
  obtain rfl : (fun l S => map ι (γ (l, S))) = γ₀ := funext fun l => funext fun S => w583709 (l, S)
  have s : w802996 (N - (n + 1)) G := fun k _ φ x o => by
    obtain ⟨i, q⟩ := w462446 G (fun i => h i * v015178 G (t i).1.1 (t i).1.2.1) (fun _ => rfl)
      (fun i => (map_mul _ _ _).trans (congrArg₂ (· * ·) (w747348 i) (((gb N A J G).2.2.2 E ι).2.1 _ _ _).symm)) k φ x ((on A J G k φ x).1 o)
    exact ⟨_, _, h i, fun j => w810668 i j (G ∘ (t i).1.1) _ (fun _ => rfl) ((map_mul _ _ _).trans (congrArg (· * map ι (G j)) (w747348 i))), q⟩
  refine ⟨s, e, fun l S => γ (l, S), (ci N n a b e A J G _ s le fun l S => IsHomogeneous.of_map inj (can.1 l S)).2 fun k _ φ x o => ⟨?_,
    fun ι' κ μ l l' S S' => w355749 ι' κ μ l l' S S' G _ (fun _ => rfl) (w676888.v472061 cr ι e _ _ κ μ l l' S S') k φ x ((on A J G k φ x).1 o)⟩⟩
  obtain ⟨i, q⟩ := w623347 G γ (fun _ => rfl) w583709 k φ x ((on A J G k φ x).1 o)
  exact ⟨i.1, i.2, q⟩

end w675311
