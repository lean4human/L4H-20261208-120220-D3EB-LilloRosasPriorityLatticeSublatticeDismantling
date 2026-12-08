-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Combinatorics.PriorityLattice.SublatticeDismantling

open D5.S3.Combinatorics.PriorityLattice
open D5.S3.Combinatorics.PriorityLattice.SublatticeDismantling

private def lilloRosasForestOrderIso (n : ℕ) :
    LilloRosasPriorityForest n ≃o PrincipalFilters.PriorityForest n where
  toFun forest := ⟨forest.parent, forest.increasing, forest.intervals⟩
  invFun forest := ⟨forest.parent, forest.increasing, forest.intervals⟩
  left_inv := by intro forest; cases forest; rfl
  right_inv := by intro forest; cases forest; rfl
  map_rel_iff' := by intro first second; rfl

private theorem lilloRosasImageClosed {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {s : Set α} (closed : lilloRosasSublatticeClosed s) :
    AmbientClosed (e '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨⟨m, hm, meet⟩, ⟨j, hj, join⟩⟩ := closed x hx y hy
  refine ⟨⟨e m, ⟨m, hm, rfl⟩, ?_⟩, ⟨e j, ⟨j, hj, rfl⟩, ?_⟩⟩
  · simpa only [Set.image_pair] using (e.isGLB_image').mpr meet
  · simpa only [Set.image_pair] using (e.isLUB_image').mpr join

private theorem lilloRosasImageDismantlable {α β : Type*} [PartialOrder α] [PartialOrder β]
    (e : α ≃o β) {s : Set α} (dismantlable : LilloRosasDismantlable s) :
    Dismantlable (e '' s) := by
  induction dismantlable with
  | singleton x =>
    simpa only [Set.image_singleton] using Dismantlable.singleton (e x)
  | @split s left right closed cover disjoint leftNonempty rightNonempty
      leftClosed rightClosed _ _ leftInduction rightInduction =>
    refine Dismantlable.split (lilloRosasImageClosed e closed) ?_ ?_
      (leftNonempty.image e) (rightNonempty.image e)
      (lilloRosasImageClosed e leftClosed) (lilloRosasImageClosed e rightClosed)
      leftInduction rightInduction
    · rw [← Set.image_union, cover]
    · apply Set.disjoint_left.mpr
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, sameImage⟩
      have sameVertex := e.injective sameImage
      subst y
      exact Set.disjoint_left.mp disjoint hx hy

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro allDismantlable
  apply SublatticeDismantling.result
  intro n positive
  let e : LilloRosasPi n ≃o PrincipalFilters.Pi n :=
    (lilloRosasForestOrderIso n).withTopCongr
  have imageDismantlable := lilloRosasImageDismantlable e (allDismantlable n positive)
  rwa [Set.image_univ_of_surjective e.surjective] at imageDismantlable
