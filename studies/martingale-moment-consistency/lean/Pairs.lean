import Support

noncomputable section
open Finset
namespace MomentPath

-- Three records with consistent pairs and an inconsistent joint history.
def origin := point 0
def firstLaw := nextLaw origin (1/4) (1/4)
def secondLaw := nextLaw origin (1/2) (3/8)
def jointLaw := nextLaw firstLaw (1/2) (3/8)

theorem origin_dist : Dist origin := point_dist (by norm_num)

theorem at_zero (f : ℝ → ℝ) : origin f = f 0 := rfl

theorem first_step : Pass origin (1/4) (1/4) ∧ cutoff origin (1/4) (1/4) = 1 := by
  apply certify origin_dist <;> norm_num [cost, at_zero, sq, liftCost, room]

theorem first_eval (f : ℝ → ℝ) :
    firstLaw f = 1/8*f 1 + 1/8*f (-1) + 3/4*f 0 := by
  norm_num [firstLaw, nextLaw, share, first_step.2, at_zero, room, sq, run_eval,
    spread, branch_eval]

theorem first_dist : Dist firstLaw := (update origin_dist first_step.1).1.dist origin_dist

theorem second_step : Pass origin (1/2) (3/8) ∧ cutoff origin (1/2) (3/8) = 3/4 := by
  apply certify origin_dist <;> norm_num [cost, at_zero, sq, liftCost, room]

theorem second_eval (f : ℝ → ℝ) :
    secondLaw f = 1/3*f (3/4) + 1/3*f (-(3/4)) + 1/3*f 0 := by
  norm_num [secondLaw, nextLaw, share, second_step.2, at_zero, room, sq, run_eval,
    spread, branch_eval]

theorem second_dist : Dist secondLaw := (update origin_dist second_step.1).1.dist origin_dist

theorem joint_step : Pass firstLaw (1/2) (3/8) ∧ cutoff firstLaw (1/2) (3/8) = 1/2 := by
  apply certify first_dist <;> norm_num [cost, first_eval, sq, liftCost, room]

theorem joint_eval (f : ℝ → ℝ) :
    jointLaw f = 1/8*f 1 + 1/8*f (-1) + 1/4*f (1/2) + 1/4*f (-(1/2)) + 1/4*f 0 := by
  norm_num [jointLaw, nextLaw, share, joint_step.2, first_eval, room, sq, run_eval,
    spread, branch_eval, point]
  ring

theorem joint_dist : Dist jointLaw := (update first_dist joint_step.1).1.dist first_dist

theorem first_third : Pass firstLaw (9/16) (99/256) := by
  refine (certify first_dist (t := 7/16) ?_ ?_ ?_ ?_ ?_ ?_).1
  all_goals norm_num [cost, first_eval, sq, liftCost, room]

theorem second_third : Pass secondLaw (9/16) (99/256) := by
  refine (certify second_dist (t := 3/16) ?_ ?_ ?_ ?_ ?_ ?_).1
  all_goals norm_num [cost, second_eval, sq, liftCost, room]

theorem fails : ¬ Pass jointLaw (9/16) (99/256) := by
  intro h
  have e := ((pass_iff_gate joint_dist).mp h).2.2 (1/4) (by norm_num)
  norm_num [joint_eval, hinge] at e

end MomentPath
